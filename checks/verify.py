#!/usr/bin/env python3
"""Check finite examples for the differential-poset realization theorem.

Standard library only, Python 3.10+. Run with: python3 verify.py
Use --export DIR to write the actual lower-cover sets in JSON.
The paper supplies the general existence proof via graph decompositions.
Computations here use the actual integral block relations, not the predicted labels.
"""

import argparse
from collections import Counter
from itertools import combinations, product
import json
from math import prod
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def mul_add(x, y, c=1):
    return [a + c * b for a, b in zip(x, y)]


def lincomb(x, y, a, b):
    return [a * u + b * v for u, v in zip(x, y)]


def extended_gcd(a, b):
    """Return g >= 0 and s,t with sa+tb=g."""
    s, t, u, v = 1, 0, 0, 1
    while b:
        q, (a, b) = a // b, (b, a % b)
        s, u, t, v = u, s - q * u, v, t - q * v
    return (a, s, t) if a >= 0 else (-a, -s, -t)


def row_basis(relations, size):
    """A square integral basis, as rows, of a full-rank relation lattice."""
    rows = [list(r) for r in sorted(set(relations)) if any(r)]
    for i in range(size):
        j = next((k for k in range(i, len(rows)) if rows[k][i]), None)
        require(j is not None, 'presentation has an unexpected free part')
        rows[i], rows[j] = rows[j], rows[i]
        for j in range(i + 1, len(rows)):
            a, b = rows[i][i], rows[j][i]
            if b:
                g, s, t = extended_gcd(a, b)
                x, y = rows[i], rows[j]
                rows[i], rows[j] = lincomb(x, y, s, t), lincomb(x, y, -b // g, a // g)
    require(not any(any(r) for r in rows[size:]), 'basis reduction failed')
    return rows[:size]


def smith(matrix):
    """Exact nonunit Smith entries of a nonsingular square integer matrix."""
    a = [row[:] for row in matrix]
    n = len(a)
    diagonal = []
    for k in range(n):
        while True:
            _, i, j = min((abs(a[i][j]), i, j) for i in range(k, n)
                          for j in range(k, n) if a[i][j])
            a[k], a[i] = a[i], a[k]
            for row in a:
                row[k], row[j] = row[j], row[k]
            if a[k][k] < 0:
                a[k] = [-x for x in a[k]]
            d = a[k][k]
            for i in range(k + 1, n):
                a[i] = mul_add(a[i], a[k], -(a[i][k] // d))
            for j in range(k + 1, n):
                q = a[k][j] // d
                for row in a:
                    row[j] -= q * row[k]
            if any(a[i][k] or a[k][i] for i in range(k + 1, n)):
                continue
            i = next((i for i in range(k + 1, n)
                      if any(c % d for c in a[i][k+1:])), None)
            if i is None:
                diagonal.append(d)
                break
            a[k] = mul_add(a[k], a[i])
    require(all(b % a == 0 for a, b in zip(diagonal, diagonal[1:])), 'Smith divisibility')
    return tuple(d for d in diagonal if d != 1)


def invariants(m, blocks):
    """Compute torsion of C and CC^T where the block rows form C.

    Singleton relations kill generators. A forest of two-term relations
    identifies the other generators up to sign, giving a projection P.
    Its kernel is in L = im(C^T). Retain EVERY block relation in PL.
    If PL = B^T Z^b, L^# = Z^m + P^T B^(-1) Z^b. The map
    (w,v) -> an integral lift of w along P, plus P^T B^(-1) v
    presents L^#/L by columns of [[B^T,-PP^T],[0,B]].
    """
    dead = {row[0] for row in blocks if len(row) == 1}
    adj = [[] for _ in range(m)]
    for row in blocks:
        live = [x for x in row if x not in dead]
        if len(live) == 2:
            i, j = live
            adj[i].append(j)
            adj[j].append(i)
    where, sign, counts = [-1] * m, [0] * m, []
    for i in range(m):
        if i in dead or sign[i]:
            continue
        where[i], sign[i] = len(counts), 1
        counts.append(0)
        stack = [i]
        while stack:
            j = stack.pop()
            counts[-1] += 1
            for v in adj[j]:
                if sign[v] == 0:
                    sign[v], where[v] = -sign[j], where[j]
                    stack.append(v)
    b = len(counts)
    relations = set()
    for row in blocks:
        r = [0] * b
        for x in row:
            if sign[x]:
                r[where[x]] += sign[x]
        if any(r):
            relations.add(tuple(r))
    base = row_basis(relations, b)
    joint = [[base[j][i] for j in range(b)] +
             [-counts[i] if i == j else 0 for j in range(b)] for i in range(b)]
    joint += [[0] * b + row for row in base]
    up, gram = smith(base), smith(joint)
    require(prod(up)**2 == prod(gram), 'lattice index check')
    return up, gram


def differential(r, lines, blocks):
    """Check every diagonal and off-diagonal entry in the first three ranks."""
    require(all(len(row) and len(set(row)) == len(row) for row in lines + blocks),
            'invalid cover set')
    require(all(0 <= x < r for row in lines for x in row), 'invalid center')
    require(all(0 <= x < len(lines) for row in blocks for x in row), 'invalid line')
    stars = [[] for _ in range(r)]
    for i, line in enumerate(lines):
        for x in line:
            stars[x].append(i)
    require(all(len(star) == r + 1 for star in stars), 'rank-one diagonal')
    def pairs(rows):
        return Counter(e for row in rows for e in combinations(sorted(row), 2))
    require(pairs(lines) == Counter(combinations(range(r), 2)), 'rank-one pairs')
    degree = Counter(x for row in blocks for x in row)
    require(all(degree[i] == r + len(line) for i, line in enumerate(lines)),
            'rank-two diagonal')
    require(pairs(stars) == pairs(blocks), 'rank-two pairs')


def factor(n, j):
    """The j-th matching, with n-1 standing for infinity."""
    return [(n-1, j)] + [((j+k) % (n-1), (j-k) % (n-1)) for k in range(1, n//2)]


def bottom(r):
    lines = list(combinations(range(r), 2)) + [(i,) for i in range(r) for _ in range(2)]
    edges = {e:i for i, e in enumerate(lines) if len(e) == 2}
    stars = [[] for _ in range(r)]
    for j, e in enumerate(lines):
        for i in e:
            stars[i].append(j)
    return lines, edges, stars


def complete(r, lines, blocks, active):
    degree = Counter(x for row in blocks for x in row)
    for j, line in enumerate(lines):
        need = r + len(line) - degree[j]
        require(need == 0 if j in active else need > 0, 'degree completion')
        blocks.extend([(j,)] * need)
    return blocks


def threshold8(omit):
    """At each point omit one edge from Chen's six-vertex set."""
    lines, edges, stars = bottom(8)
    blocks = []
    for i, star in enumerate(stars):
        missing = edges[tuple(sorted((i, omit[i])))]
        live = [j for j in star if len(lines[j]) == 2 and j != missing]
        out = [j for j in star if j not in live]
        for k in range(5):
            for a, b in factor(6, k):
                blocks.append((live[a], live[b]) + ((out[k],) if k < 3 else ()))
        blocks.append(tuple(out))
        blocks.extend([(j, ) for j in out for _ in range(1 if j == missing else 5)])
    return 8, lines, blocks


def group_add(a, b, moduli):
    return tuple((x+y) % d for x, y, d in zip(a, b, moduli))


def group_neg(a, moduli):
    return tuple(-x % d for x, d in zip(a, moduli))


def template(moduli, dimension):
    """Blocks on one star. Coordinates are (nonzero label, vector over F3)."""
    zero = (0,) * len(moduli)
    labels = list(product(*(range(d) for d in moduli)))[1:]
    h = len(labels) + 1
    vmod = (3,) * dimension
    vectors = list(product(*([range(3)] * dimension)))
    t = len(vectors)
    r = h * (t-1)
    o = t-h+1
    require(2 <= o <= t-1, 'need h+1 <= t and h >= 2')
    live = list(product(labels, vectors))
    idx = {v:i for i, v in enumerate(live)}
    # Opposite pairs, and a spread of the nonzero involutions.
    inv = {a:group_neg(a, moduli) for a in labels}
    sign_pairs = [(a, inv[a]) for a in labels if a < inv[a]]
    involutions = {a for a in labels if a == inv[a]}
    require(sum(1 for _ in involutions) in (0, 3),
            'the examples use binary dimension 0 or 2')
    spread = [tuple(sorted(involutions))] if involutions else []
    # The all-label blocks are disjoint, one per index.
    rows = {tuple(idx[a, x] for a in labels) for x in vectors}
    for i, (a, x) in enumerate(live):
        for j in range(i+1, len(live)):
            b, y = live[j]
            if x == y:
                continue
            c = group_neg(group_add(a, b, moduli), moduli)
            if c == zero:
                rows.add((i, j))
            else:
                z = group_neg(group_add(x, y, vmod), vmod)
                rows.add(tuple(sorted((i, j, idx[c, z]))))
    for k, d in enumerate(vectors[1:o+1]):
        outside = len(live) + k
        for x in vectors:
            plus = group_add(x, d, vmod)
            minus = group_add(x, group_neg(d, vmod), vmod)
            for a, b in sign_pairs:
                row = tuple(sorted((idx[a, x], idx[b, plus])))
                rows.remove(row)
                rows.add(row + (outside,))
            for a, b, c in spread:
                row = tuple(sorted((idx[a, x], idx[b, plus], idx[c, minus])))
                rows.remove(row)
                rows.add(row + (outside,))
    rows.add(tuple(range(len(live), r+1)))
    return r, labels, t, sorted(rows)


def examples(moduli, dimension, twists):
    r, labels, t, local = template(moduli, dimension)
    lines, edges, stars = bottom(r)
    colors = [[] for i in range(r)]
    active = set()
    for j in range(t*len(labels)):
        for u, v in factor(r, j):
            edge = edges[min(u, v), max(u, v)]
            colors[u].append(edge)
            colors[v].append(edge)
            active.add(edge)
    for i in range(r):
        colors[i] += [x for x in stars[i] if x not in active]
        require(sorted(colors[i]) == stars[i], 'star assignment')
    for name, differences, target in twists:
        at = colors[0][:]
        for i, difference in enumerate(differences):
            a = next(a for a in labels if any(group_add(a, difference, moduli)))
            b = group_add(a, difference, moduli)
            require(2+i < t, 'reserved edges')
            j, k = labels.index(a)*t + 2+i, labels.index(b)*t + 2+i
            at[j], at[k] = at[k], at[j]
        blocks = [tuple(star[j] for j in row)
                  for star in [at] + colors[1:] for row in local]
        complete(r, lines, blocks, active)
        yield name, r, lines, blocks, target


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--export', type=Path, help='write cover sets to this directory')
    args = parser.parse_args()
    if args.export:
        args.export.mkdir(parents=True, exist_ok=True)
    def check(name, r, lines, blocks, expected):
        differential(r, lines, blocks)
        result = invariants(len(lines), blocks)
        require(result == expected, f'{name} got {result}, expected {expected}')
        print(f'{name:16s} (1, {r}, {len(lines)}, {len(blocks)})   T={result[0]}   G={result[1]}')
        if args.export:
            data = dict(r=r, rank1=[[0]]*r, rank2=lines, rank3=blocks)
            (args.export / (name+'.json')).write_text(json.dumps(data)+'\n')
    check('Chen-r8', *threshold8([i^1 for i in range(8)]), ((2,), (2,2)))
    check('Seven-r8', *threshold8([7]*7+[6]), ((2,), (4,)))
    check('Cycle-r8', *threshold8([(i+1) % 8 for i in range(8)]), ((), ()))
    check(*next(examples((3,), 2, [('ternary', [], ((3,), (3,3)))])))
    cases = [('C4xC2', [], ((2,4), (2,2,4,4))),
             ('C4', [(0,1)], ((4,), (4,4))),
             ('C2xC2', [(2,0)], ((2,2), (2,2,2,2))),
             ('C2', [(1,0)], ((2,), (2,2))),
             ('trivial', [(1,0), (0,1)], ((), ()))]
    base = None
    for name, r, lines, blocks, expected in examples((4,2), 2, cases):
        check(name, r, lines, blocks, expected)
        if base is None:
            base = blocks
        require(len(blocks) == len(base), 'common rank-three size')
        for row, ref in zip(blocks, base):
            require(len(row) == len(ref), 'block size changed')
            if set(row) != set(ref):
                require(all(0 in lines[j] for j in row + ref), 'change outside first star')
    print('PASS. Entries are nonunit finite Smith factors. Empty tuples indicate trivial torsion.')


if __name__ == '__main__':
    main()
