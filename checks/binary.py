#!/usr/bin/env python3
"""Exact examples for the parameter theorem when Tor(coker U2) has order two.

This script uses only verify.py and Python's standard library. With r a multiple
of four, an optional active subset of n > r/2+2 points gives a regular graph.
All r points use identical local block templates even when n varies.
"""
from itertools import combinations
from verify import bottom, factor, differential, complete, invariants, require


def make_example(r, n=None):
    """Return the first incidence ranks and the binary kernel support."""
    require(r % 2 == 0 and r >= 8, 'use even r at least eight')
    lines, edges, stars = bottom(r)

    def edge(i, j):
        return edges[tuple(sorted((i, j)))]

    four = {}
    if r % 4 == 0:
        s = r // 2 + 2
        n = n if n is not None else r
        require(s < n <= r, 'invalid support graph size')
        active = {edge(i, (i+j) % n) for i in range(n) for j in range(1, 1+s//2)}
    elif r == 10:
        four = {i: [edge(i,(i+j) % 10) for j in range(1,5)] for i in range(r)}
        active = {x for group in four.values() for x in group}
    else:
        t = r // 4
        four = {i: [edge(i,t+1+(i+j) % (t+1)) for j in range(4)] for i in range(t+1)}
        active = {x for group in four.values() for x in group}
        active.update(edge(i,j) for i in range(2*t+2) for j in range(2*t+2,r))

    blocks = []
    for i, star in enumerate(stars):
        special = four.get(i, [])
        inside = special + [x for x in star if x in active and x not in special]
        if not inside:
            # At a remaining point, every designated edge is killed by
            # singleton completion at its other end in the active subset.
            inside = [edge(i, j) for j in range(r//2+2)]
        outside = [x for x in star if x not in inside]
        s = len(inside)
        small = {tuple(sorted(e)) for e in combinations(inside, 2)}
        small.difference_update(tuple(sorted(e)) for e in combinations(special, 2))
        if special:
            small.add(tuple(special))
        # Use only intact parallel classes, allowing the four-block to
        # replace two internal matching edges in one special class.
        count = 0
        for k in range(s-1):
            pairs = [tuple(sorted((inside[x],inside[y]))) for x,y in factor(s,k)
                     if x >= len(special) or y >= len(special)]
            if special and 2 * len(pairs) == s-4:
                pairs.append(tuple(special))
            if sum(map(len,pairs)) != s:
                continue
            if count == len(outside):
                break
            for group in pairs:
                small.remove(group)
                blocks.append(group + (outside[count],))
            count += 1
        require(count == len(outside), 'not enough parallel classes')
        blocks.extend(sorted(small))
        blocks.append(tuple(outside))
    complete(r, lines, blocks, active)
    return lines, blocks, active


def check(r, n=None):
    lines, blocks, active = make_example(r, n)
    differential(r, lines, blocks)
    require(all(sum(v in active for v in row) % 2 == 0 for row in blocks),
            'not a binary kernel vector')
    result = invariants(len(lines), blocks)
    require(result == ((2,), (4,) if len(active) % 2 else (2,2)), 'wrong invariant factors')
    print(f'r={r:2} points={n or r:2} p3={len(blocks):6} weight={len(active):4} '
          f'norm={len(active) % 4}/4 T={result[0]} G={result[1]}')
    return len(blocks), len(active) % 4


if __name__ == '__main__':
    for parameter in range(8, 35, 2):
        size, _ = check(parameter)
        if parameter % 8 == 0:
            cases = [check(parameter, n) for n in
                     range(parameter//2+3, min(parameter+1,parameter//2+7))]
            require(all(m == size for m,_ in cases), 'different rank sizes')
            if parameter >= 16:
                require({w for _,w in cases} == set(range(4)), 'missing marked norm')
    print('PASS. All finite binary examples and shared rank sizes verified.')
