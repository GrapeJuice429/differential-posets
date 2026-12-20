"""Independent reconstruction of the finite examples in realization.tex.
Only Python's standard library is used. No imports or inputs from the project."""

from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from math import prod


def edge(i, j):
    assert i != j
    return min(i, j), max(i, j)


def priv(i):
    return [(i, i), (i, -1)]


def fan(r, i):
    return [edge(i, j) for j in range(r) if j != i] + priv(i)


def pairs(xs):
    return {tuple(sorted(x)) for x in combinations(xs, 2)}


def factor(xs, c):
    n = len(xs) - 1
    assert n % 2 == 1
    return [(xs[n], xs[c])] + [(xs[(c - j) % n], xs[(c + j) % n]) for j in range(1, (n + 1) // 2)]


def basis(H):
    if not H:
        return []
    a = [list(row) for row in sorted(set(H)) if any(row)]
    d = len(H[0])
    for j in range(d):
        # unimodular row operations only
        candidates = [i for i in range(j, len(a)) if a[i][j]]
        assert candidates
        t = min(candidates, key=lambda i: abs(a[i][j]))
        a[j], a[t] = a[t], a[j]
        for i in range(j + 1, len(a)):
            while a[i][j]:
                k = a[j][j] // a[i][j]
                a[j], a[i] = a[i], [x - k * y for x, y in zip(a[j], a[i])]
        if a[j][j] < 0:
            a[j] = [-x for x in a[j]]
        for i in range(j):
            k = a[i][j] // a[j][j]
            a[i] = [x - k * y for x, y in zip(a[i], a[j])]
    assert all(not any(row) for row in a[d:])
    return a[:d]


def smith(a):
    a = [list(t) for t in a]
    n = len(a)
    factors = []
    for k in range(n):
        I = range(k, n)
        while True:
            _, i, j = min((abs(a[i][j]), i, j) for i in I for j in I if a[i][j])
            a[k], a[i] = a[i], a[k]
            for row in a:
                row[k], row[j] = row[j], row[k]
            if a[k][k] < 0:
                a[k] = [-x for x in a[k]]
            d = a[k][k]
            for i in range(k + 1, n):
                q = a[i][k] // d
                a[i] = [x - q * y for x, y in zip(a[i], a[k])]
            for j in range(k + 1, n):
                q = a[k][j] // d
                for row in a:
                    row[j] -= q * row[k]
            if any(a[i][k] or a[k][i] for i in range(k + 1, n)):
                continue
            off = next((i for i in I if any(a[i][j] % d for j in I)), None)
            if off is None:
                break
            a[k] = [x + y for x, y in zip(a[k], a[off])]
        assert all(a[k][t] == a[t][k] == 0 for t in range(n) if t != k)
        assert not factors or d % factors[-1] == 0
        factors.append(d)
    return tuple(x for x in factors if x > 1)


def quotients(lines, blocks):
    zero = {row[0] for row in blocks if len(row) == 1}
    parent = {v: (v, 1) for v in lines}

    def find(v):
        w, a = parent[v]
        if w == v:
            return w, 1
        u, b = find(w)
        parent[v] = (u, a * b)
        return u, a * b

    while True:
        reduced = [tuple(v for v in row if v not in zero) for row in blocks]
        new = {row[0] for row in reduced if len(row) == 1}
        if not new:
            break
        zero.update(new)
    for row in reduced:
        if len(row) != 2:
            continue
        v, a = find(row[0])
        w, b = find(row[1])
        if v != w:
            parent[v] = (w, -b * a)
    keep = sorted({find(v)[0] for v in lines if v not in zero})
    idx = {v: i for i, v in enumerate(keep)}
    b = len(keep)
    pp = [0] * b
    for v in lines:
        if v not in zero:
            pp[idx[find(v)[0]]] += 1
    relations = []
    for row in reduced:
        z = [0] * b
        for v in row:
            w, a = find(v)
            z[idx[w]] += a
        if any(z):
            relations.append(tuple(z))
    s = basis(relations)
    assert len(s) == b
    t = smith(s)
    # Columns generate the relations, the row basis S maps L onto Im S^t.
    p = [[s[j][i] for j in range(b)] + [-pp[i] * (j == i) for j in range(b)] for i in range(b)]
    p += [[0] * b + row for row in s]
    g = smith(p)
    assert prod(g) == prod(t) ** 2
    return t, g, b


def verify(title, r, blocks, expect, t, g, witness=None):
    lines = set().union(*(set(fan(r, i)) for i in range(r)))
    assert len(lines) == r * (r + 3) // 2
    want = Counter(pair for i in range(r) for pair in pairs(fan(r, i)))
    got = Counter(pair for row in blocks for pair in pairs(row))
    assert all(len(set(row)) == len(row) > 0 for row in blocks)
    assert got == want and all(q == 1 for q in want.values())
    degrees = Counter(x for row in blocks for x in row)
    assert degrees == {v: r + (1 if v[1] in (-1, v[0]) else 2) for v in lines}
    assert expect is None or len(blocks) == expect, (title, len(blocks))
    result = quotients(lines, blocks)
    assert result[:2] == (t, g), (title, result)
    if witness:
        p, weight, w = witness
        assert all(sum(w.get(v, 0) for v in row) % p == 0 for row in blocks)
        assert sum(u * u for u in w.values()) == weight
        assert p != 2 or (r * weight) % 8 == 0
    digest = sha256(repr(sorted(tuple(sorted(row)) for row in blocks)).encode()).hexdigest()
    print(
        f"PASS {title:19} ranks=(1,{r},{len(lines)},{len(blocks)}) T={t} G={g} residual_dim={result[2]} witness={witness[:2] if witness else '-'} rows_sha256={digest}",
        flush=True,
    )


def complete(r, blocks):
    loads = Counter(v for row in blocks for v in row)
    for v, n in loads.items():
        target = r + (1 if v[1] in (-1, v[0]) else 2)
        assert n <= target
        blocks.extend([(v,)] * (target - n))


def ordinary_slots(slots, outside):
    s = len(slots)
    assert len(outside) <= s - 1
    return [tuple(outside)] + [
        tuple(e) + ((outside[j],) if j < len(outside) else ())
        for j in range(s - 1)
        for e in factor(slots, j)
    ]


def binary_regular(r, n):
    h = r // 4 + 1
    B = []
    marked = set()
    for i in range(r):
        if i < n:
            choices = [(i + u) % n for j in range(1, h + 1) for u in [j, -j]]
        else:
            choices = list(range(2 * h))
        slots = [edge(i, j) for j in choices]
        if i < n:
            marked.update(slots)
        outside = sorted(set(fan(r, i)) - set(slots))
        B += ordinary_slots(slots, outside)
    complete(r, B)
    return B, {v: 1 for v in marked}


def threshold():
    for name, n, t, g, crit in [
        ("cycle", 0, (), (), 171),
        ("matching", 8, (2,), (2, 2), 173),
        ("seven", 7, (2,), (4,), 172),
    ]:
        if n:
            B, w = binary_regular(8, n)
        else:
            B = []
            for i in range(8):
                out = [edge(i, (i + 1) % 8)] + priv(i)
                B += ordinary_slots(sorted(set(fan(8, i)) - set(out)), out)
            complete(8, B)
            w = {}
        verify("threshold " + name, 8, B, 216, t, g, (2, n * 3, w))
        assert len(B) - 44 - 1 + len(g) == crit


def ternary():
    P = {1, 2, 3, 4, 5, 8, 10}
    M = {6, 7, 9, 11}
    Q = {1, 5, 6, 9}
    local = [tuple(sorted(Q))] + [
        (p, m) for p, m in product(sorted(P), sorted(M)) if not {p, m} <= Q
    ]
    local += [(6, 7, 11), (1, 2, 8), (3, 5, 8), (4, 5, 10), (1, 3, 4)]
    attaches = [
        [(1, 2, 8), (3, 6), (4, 7), (10, 9), (5, 11)],
        [(3, 5, 8), (2, 6), (1, 7), (4, 9), (10, 11)],
    ]
    missing = {(1, 10), (2, 3), (2, 4), (2, 5), (2, 10), (3, 10), (4, 8), (7, 9), (8, 10), (9, 11)}
    assert pairs(range(1, 12)) - set().union(*(pairs(b) for b in local)) == missing
    cnt = Counter(a for row in local for a in row)
    assert [cnt[i] for i in range(1, 7)] == [5, 5, 6, 6, 5, 7]
    assert [cnt[12 - i] for i in range(1, 7)] == [8, 5, 6, 6, 8, 7]
    B = []
    w = {}
    for i in range(12):

        def v(a, i=i):
            return edge(i, (i + a) % 12)

        for row in local:
            B.append(
                tuple(map(v, row))
                + tuple(priv(i)[j] for j, match in enumerate(attaches) if row in match)
            )
        B.append(tuple(priv(i)))
        B.extend([(a,) for a in priv(i)] * 7)
        for a in P | M:
            sign = (-1) ** i * (1 if a in P else -1)
            assert w.setdefault(v(a), sign) == sign
    assert len(B) == 12 * 45
    trs = {
        tuple(sorted((i + x) % 12 for x in t))
        for t in [(0, 4, 8), (0, 1, 10), (0, 2, 4), (0, 2, 5)]
        for i in range(12)
    }
    assert len(trs) == 40
    T = [tuple(combinations(t, 2)) for t in trs]
    assert [sum((0, k) in row for row in T) for k in range(1, 7)] == [1, 4, 2, 2, 1, 0]
    verify("ternary", 12, B + T, 580, (3,), (3, 3), (3, 66, w))


def twelve():
    hi = set(range(6))
    lo = set(range(6, 12))
    marked = sorted((h, l) for h in hi for l in [6, 7, 8] if h // 2 != l - 6)
    live = (
        set(product(hi, lo))
        | {edge(6 + i, 6 + (i + 1) % 6) for i in range(6)}
        | {(h, k) for h, k in combinations(sorted(hi), 2) if h // 2 != k // 2}
    )
    assert len(marked) == 12 and len(live) == 54
    B = []
    for i in range(12):
        slots = sorted(live.intersection(fan(12, i)))
        out = sorted(set(fan(12, i)) - set(slots))
        if i >= 9:
            B += ordinary_slots(slots, out)
            continue
        markedHere = sorted(set(slots) & set(marked))
        if i < 6:
            a = [e for e in slots if max(e) < 6]
            b = [e for e in slots if max(e) >= 6 and e not in markedHere]
            sets = [tuple(a), tuple(b)]
            left = a + [markedHere[0]]
            right = b + [markedHere[1]]
        else:
            left = markedHere
            right = [e for e in slots if e not in markedHere]
            sets = [tuple(left)]
        base = pairs(slots) - set().union(*(pairs(s) for s in sets))
        base.update(sets)
        matches = [
            {tuple(sorted((e, right[(j + k) % len(left)]))) for j, e in enumerate(left)}
            for k in range(3 if i < 6 else 4)
        ]
        if i >= 6:
            matches.append({tuple(left), tuple(right[:2]), tuple(right[2:])})
        assert len(matches) == len(out)
        assert all(match <= base for match in matches)
        B.append(tuple(out))
        for row in base:
            B.append(row + tuple(out[k] for k, m in enumerate(matches) if row in m))
    complete(12, B)
    verify("binary second", 12, B, 600, (2,), (2, 2), (2, 54, {e: 1 for e in live}))
    B, w = binary_regular(12, 12)
    verify("binary first", 12, B, None, (2,), (2, 2), (2, 48, w))
    for n in range(11, 15):
        B, w = binary_regular(16, n)
        verify("r16 n=" + str(n), 16, B, 1328, (2,), ((4,) if n % 2 else (2, 2)), (2, n * 5, w))


def table64():
    A = list(product(range(4), range(2)))[1:]
    X = list(product(range(3), repeat=2))
    neg = lambda a, b=(0, 0): ((-a[0] - b[0]) % 4, (-a[1] - b[1]) % 2)
    third = lambda x, y: ((-x[0] - y[0]) % 3, (-x[1] - y[1]) % 3)
    shift = lambda x, s: (x[0], (x[1] + s) % 3)
    local = {tuple((a, x) for a in A) for x in X}
    for (a, x), (b, y) in combinations(product(A, X), 2):
        if x == y:
            continue
        c = neg(a, b)
        row = [(a, x), (b, y)]
        if c != (0, 0):
            row.append((c, third(x, y)))
        local.add(tuple(sorted(row)))
    attached = {}
    for u, d in enumerate([1, -1]):
        for x in X:
            for a in [(1, 0), (1, 1)]:
                k = tuple(sorted([(a, x), (neg(a), shift(x, d))]))
                assert k in local and k not in attached
                attached[k] = u
            k = tuple(sorted([((0, 1), x), ((2, 0), shift(x, d)), ((2, 1), shift(x, -d))]))
            assert k in local and k not in attached
            attached[k] = u
    assert len(local) == 765 and len(attached) == 54
    locations = [{} for _ in range(64)]
    tags = {}
    for j, z in enumerate(product(A, X)):
        for i, k in factor(list(range(64)), j):
            locations[i][z] = locations[k][z] = edge(i, k)
            assert edge(i, k) not in tags
            tags[edge(i, k)] = z[0]
    assert len(tags) == 2016
    assert set(Counter(tags.values()).values()) == {288}

    def star(i, table):
        private = priv(i)
        rows = [tuple(private)]
        for a in sorted(local):
            rows.append(
                tuple(table[x] for x in a) + ((private[attached[a]],) if a in attached else ())
            )
        ct = Counter(v for row in rows for v in row)
        assert len(ct) == 65 and all(n == (28 if v in private else 33) for v, n in ct.items())
        return rows

    others = [row for i in range(63) for row in star(i, locations[i])]
    cases = [
        ([], (2, 4), (2, 2, 4, 4)),
        ([(0, 1)], (4,), (4, 4)),
        ([(2, 0)], (2, 2), (2, 2, 2, 2)),
        ([(1, 0)], (2,), (2, 2)),
        ([(1, 0), (0, 1)], (), ()),
    ]
    for k, (ds, t, g) in enumerate(cases):
        table = locations[63].copy()
        for j, d in enumerate(ds):
            a = next(v for v in A if neg(v) != d)
            b = neg(neg(a, d))
            x = X[j + 2]
            table[a, x], table[b, x] = table[b, x], table[a, x]
        B = others + star(63, table)
        complete(64, B)
        verify("table64 row " + str(k + 1), 64, B, 53760, t, g)
        subgroup = {
            ((i * c[0] + j * d[0]) % 4, (i * c[1] + j * d[1]) % 2)
            for i, j in product(range(4), repeat=2)
            for c, d in [(ds + [(0, 0)] * 2)[:2]]
        }
        assert prod(t) * len(subgroup) == 8
        for row in B:
            a, b = map(sum, zip(*(tags.get(v, (0, 0)) for v in row)))
            assert (a % 4, b % 2) in subgroup


if __name__ == "__main__":
    threshold()
    ternary()
    twelve()
    table64()
