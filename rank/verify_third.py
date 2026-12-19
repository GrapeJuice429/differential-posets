#!/usr/bin/env python3
"""An exact finite certificate for negative third differences when r=2."""
from collections import Counter
from itertools import combinations

R = 2
BIG = {
    4: ((0, 1, 2, 3),),
    5: ((0, 1, 3), (0, 2, 13), (0, 4, 14), (0, 5, 6),
        (0, 7, 8, 16), (1, 2, 9), (3, 9, 10), (5, 11, 12)),
}
SKIP = {4: {2, 3, 5, 8, 10, 11}, 5: {14, 19, 21, 28, 30, 36, 37, 38}}


def transpose(level, width):
    stars = [[] for _ in range(width)]
    for i, block in enumerate(level):
        for v in block:
            stars[v].append(i)
    return tuple(tuple(b) for b in stars)


def complete(level, big, r=R):
    edges = {(i, j) for i, j in combinations(range(len(level)), 2)
             if set(level[i]).intersection(level[j])}
    for block in big:
        for pair in combinations(block, 2):
            edges.remove(pair)
    rows = big + tuple(sorted(edges))
    used = Counter(x for row in rows for x in row)
    return rows + tuple((x,) for x, b in enumerate(level)
                        for _ in range(len(b) + r - used[x]))


def build(m):
    levels = [((),)]
    for i in range(1, m + 1):
        levels.append(complete(levels[-1], BIG.get(i, ())))
    low = levels[-1]
    reflected = transpose(low, len(levels[-2])) + tuple(
        (i,) for i in range(len(low)) for _ in range(R))
    levels.append(reflected)
    stars = transpose(reflected, len(low))
    rows = []
    singles = [R] * len(reflected)
    for i, block in enumerate(stars):
        if len(low[i]) > 2 or i in SKIP[m]:
            rows.append(block)
            continue
        # The final vertex is one of the two private singleton successors.
        assert reflected[block[-1]] == (i,)
        rows.append(block[:-1])
        rows.extend((v, block[-1]) for v in block[:-1])
        for v in block[:-1]:
            singles[v] -= 1
        singles[block[-1]] -= len(block) - 2
    assert min(singles) >= 0
    rows.extend((x,) for x, t in enumerate(singles) for _ in range(t))
    levels.append(tuple(rows))
    return levels


def gram(blocks):
    return Counter((a, b) for row in blocks for a in row for b in row)


def check(levels, marked=False, r=R):
    assert levels[0] == ((),)
    for i in range(1, len(levels)):
        lower, level = levels[i - 1], levels[i]
        for row in level:
            assert row and len(row) == len(set(row))
            assert 0 <= min(row) and max(row) < len(lower)
        stars = transpose(lower, len(levels[i - 2]) if i >= 2 else 0)
        goal = gram(stars)
        for v in range(len(lower)):
            goal[v, v] += r
        assert gram(level) == goal, i
        if marked and i % 2 == 0:
            assert level[0] == stars[0], i


def splice(levels, Q, S):
    T = levels[-1]
    a, b = len(T), len(levels[-2]) if len(levels) >= 2 else 0
    TT = transpose(T, b)
    for k in range(len(Q) - 1):
        rows = []
        split = a * len(Q[k])
        for i, row in enumerate(Q[k + 1]):
            for x in range(a):
                block = tuple(j * a + x for j in row)
                if k % 2 and i == 0:
                    block += tuple(split + y for y in T[x])
                rows.append(block)
        for i, row in enumerate(S[k]):
            for y in range(b):
                block = tuple(split + j * b + y for j in row)
                if k % 2 == 0 and i == 0:
                    block += TT[y]
                rows.append(block)
        levels.append(tuple(rows))


def third(P):
    return len(P[-1]) - 3 * len(P[-2]) + 3 * len(P[-3]) - len(P[-4])


def main():
    if not __debug__:
        raise RuntimeError("Run without -O.")
    Q, S = build(5), build(4)
    for h, P, counts in [(5, Q, {1: 7, 2: 17}), (4, S, {1: 8, 2: 6})]:
        check(P, marked=True)
        used = [row for i, row in enumerate(P[h])
                if len(row) <= 2 and i not in SKIP[h]]
        assert Counter(map(len, used)) == counts
        assert max(Counter(x for row in used for x in row).values()) <= 2
        saving = sum(map(len, used))
        assert len(P[-1]) == 2 * len(P[-2]) + len(P[-3]) - saving
        print("Selected", counts, "saving", saving)
        print("Sizes", list(map(len, P)), "third difference", third(P))
    assert third(Q) == -3 and third(S) == 2
    levels = [((),)]
    for _ in range(2):
        a = len(levels[-1])
        b = len(levels[-2]) if len(levels) >= 2 else 0
        splice(levels, Q, S)
        assert third(levels) == -3 * a + 2 * b < 0
        print("Rank", len(levels) - 1, "third difference", third(levels))
    check(levels)
    print("All checks passed.")


if __name__ == '__main__':
    main()
