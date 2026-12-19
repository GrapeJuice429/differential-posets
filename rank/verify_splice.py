#!/usr/bin/env python3
"""Finite certificate for negative second differences at every positive multiple of 12.

Run with Python 3, standard library only. A rank is a tuple of lower-cover blocks.
Element numbers start at zero afresh in each rank. In both auxiliary posets the
distinguished element of every even rank is element zero.
"""
from collections import Counter
from itertools import combinations


Q_BIG = {
    6: ((0, 1, 2),),
    7: ((0, 3, 7), (0, 4, 8), (1, 2, 5)),
    8: ((0, 1, 3, 4), (2, 5, 7), (2, 6, 9)),
    9: ((0, 3, 11), (0, 4, 5), (0, 6, 7, 8), (0, 9, 10), (1, 2, 14),
        (1, 3, 4), (1, 9, 11), (2, 10, 12), (2, 13, 17)),
    10: ((0, 1, 2, 3, 9), (0, 5, 6), (1, 5, 12), (2, 15, 17), (2, 18, 27),
         (3, 6, 10), (3, 7, 11), (4, 5, 13), (4, 6, 11), (4, 7, 10),
         (4, 8, 21), (7, 8, 19), (8, 20, 24), (16, 22, 23)),
}
Q_PAIRS = ((0, 12), (1, 13), (2, 16), (5, 10), (6, 28), (7, 9), (8, 11),
           (14, 29), (15, 22), (17, 26), (18, 30), (19, 20), (21, 24),
           (23, 31), (25, 32))

R_BIG = {
    6: ((0, 1, 2),),
    7: ((0, 1, 3), (0, 4, 8), (1, 2, 5)),
    8: ((0, 1, 3, 4), (0, 2, 6), (2, 3, 5), (5, 9, 10)),
    9: ((0, 1, 5), (0, 2, 17), (0, 4, 11), (0, 6, 7, 8), (1, 2, 10),
        (1, 4, 12), (1, 9, 13), (2, 3, 9), (3, 16, 20)),
}
R_PAIRS = ((0, 18), (2, 19), (3, 13), (4, 5), (7, 14), (8, 21), (9, 10),
           (11, 12), (15, 22), (16, 23))


def transpose(level, width):
    upper = [[] for _ in range(width)]
    for vertex, block in enumerate(level):
        for lower in block:
            upper[lower].append(vertex)
    return tuple(tuple(b) for b in upper)


def complete(level, big):
    """Complete the ordered large blocks by lexicographic pairs and singletons."""
    edges = {(x, y) for x, y in combinations(range(len(level)), 2)
             if set(level[x]).intersection(level[y])}
    for block in big:
        for edge in combinations(block, 2):
            edges.remove(edge)
    blocks = big + tuple(sorted(edges))
    used = Counter(x for block in blocks for x in block)
    return blocks + tuple((x,) for x, lower in enumerate(level)
                          for _ in range(len(lower) + 1 - used[x]))


def reflect(ranks):
    stars = transpose(ranks[-1], len(ranks[-2]))
    return stars + tuple((x,) for x in range(len(ranks[-1])))


def build(big, pairs):
    ranks = [((),)]
    for i in range(1, max(big) + 1):
        ranks.append(complete(ranks[-1], big.get(i, ())))
    centers = [ranks[-1].index(pair) for pair in pairs]
    ranks.append(reflect(ranks))
    blocks = list(reflect(ranks))
    # Replace each disjoint triple and its three singleton blocks by its pairs.
    for j in centers:
        triple = blocks[j]
        assert len(triple) == 3
        blocks[j] = None
        for v in triple:
            blocks.remove((v,))
        blocks.extend(combinations(triple, 2))
    ranks.append(tuple(block for block in blocks if block is not None))
    return ranks


def gram(rows):
    return Counter((a, b) for row in rows for a in row for b in row)


def check(ranks, marked=False):
    assert ranks[0] == ((),)
    for i in range(1, len(ranks)):
        lower, level = ranks[i - 1], ranks[i]
        for block in level:
            assert block and len(set(block)) == len(block)
            assert min(block) >= 0 and max(block) < len(lower)
        stars = transpose(lower, len(ranks[i - 2]) if i >= 2 else 0)
        target = gram(stars)
        target.update((v, v) for v in range(len(lower)))
        assert gram(level) == target, i
        if marked and i % 2 == 0:
            assert level[0] == stars[0], i


def splice(ranks, Q, R):
    """Apply the twelve-rank extension to the input poset in place."""
    T = ranks[-1]
    a, b = len(T), len(ranks[-2]) if len(ranks) >= 2 else 0
    TT = transpose(T, b)
    for k in range(12):
        blocks = []
        split = a * len(Q[k])
        for i, row in enumerate(Q[k + 1]):
            for x in range(a):
                block = tuple(j * a + x for j in row)
                if k % 2 and i == 0:
                    block += tuple(split + y for y in T[x])
                blocks.append(block)
        for i, row in enumerate(R[k]):
            for y in range(b):
                block = tuple(split + j * b + y for j in row)
                if k % 2 == 0 and i == 0:
                    block += TT[y]
                blocks.append(block)
        ranks.append(tuple(blocks))
    assert len(ranks[-1]) - 2 * len(ranks[-2]) + len(ranks[-3]) == -a


def main():
    if not __debug__:
        raise RuntimeError("Run without the -O option to enable checks.")
    Q = build(Q_BIG, Q_PAIRS)
    R = build(R_BIG, R_PAIRS)
    check(Q, marked=True)
    check(R, marked=True)
    q, r = list(map(len, Q)), list(map(len, R))
    assert q == [1, 1, 2, 3, 5, 7, 11, 16, 23, 33, 47, 80, 112]
    assert r == [1, 1, 2, 3, 5, 7, 11, 16, 24, 34, 58, 82]
    print("Q", q)
    print("R", r)
    ranks = [((),)]
    for _ in range(2):
        splice(ranks, Q, R)
    check(ranks)
    p = list(map(len, ranks))
    print("Spliced poset through rank 24", p)
    print("Second differences at 12 and 24", [p[i]-2*p[i-1]+p[i-2] for i in (12, 24)])
    print("All marked identities and all differential identities checked.")


if __name__ == '__main__':
    main()
