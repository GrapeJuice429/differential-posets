"""Independent reconstruction of all five 64-point examples of realization.tex."""

from collections import Counter
from itertools import combinations, product

from audit_reduction import e, pv, verify

A = [x for x in product(range(4), range(2)) if any(x)]
X = list(product(range(3), repeat=2))


def add(a, b):
    return ((a[0] + b[0]) % 4, (a[1] + b[1]) % 2)


def neg(a):
    return ((-a[0]) % 4, a[1])


def op(x, y):
    return ((-x[0] - y[0]) % 3, (-x[1] - y[1]) % 3)


def shift(x, d):
    return ((x[0] + d[0]) % 3, (x[1] + d[1]) % 3)


def pattern():
    blocks = {frozenset((a, x) for a in A) for x in X}
    for (a, x), (b, y) in combinations(product(A, X), 2):
        if x == y:
            continue
        c = neg(add(a, b))
        pair = {(a, x), (b, y)}
        if any(c):
            pair.add((c, op(x, y)))
        blocks.add(frozenset(pair))
    blocks = {k: list(k) for k in blocks}
    for i, d in enumerate([(0, 1), (0, 2)]):
        for group in [[(1, 0), (3, 0)], [(1, 1), (3, 1)], [(0, 1), (2, 0), (2, 1)]]:
            for x in X:
                key = frozenset(zip(group, [x, shift(x, d), op(x, shift(x, d))]))
                assert len(blocks[key]) == len(group)
                blocks[key].append(i)
    rows = [*blocks.values(), [0, 1]]
    assert len(rows) == 766
    reps = Counter(u for b in rows for u in b)
    assert all(reps[z] == 33 for z in product(A, X)) and reps[0] == reps[1] == 28
    return rows


def trial(rows, offsets, title, pi, ds, T, G):
    slots = [dict(enumerate(pv(i))) for i in range(64)]
    labels = {}
    for i, j in combinations(range(64), 2):
        color = (i + j) % 63 if j < 63 else 2 * i % 63
        a = A[color // 9]
        x = X[color % 9]
        slots[i][a, x] = slots[j][a, x] = e(i, j)
        labels[e(i, j)] = pi(a)
    assert all(len(s) == 65 for s in slots)
    for index, d in enumerate(offsets, 2):
        a = next(a for a in A if any(add(a, d)))
        b = add(a, d)
        s = slots[63]
        x = X[index]
        assert pi(a) == pi(b)
        s[a, x], s[b, x] = s[b, x], s[a, x]
    blocks = [[s[w] for w in b] for s in slots for b in rows]
    q = verify(64, title, blocks, T, G, (ds, labels) if ds else None, expected=(2144, 53760))
    assert all(t % 16 == 0 for row in q for t in row)


if __name__ == "__main__":
    rows = pattern()
    trial(rows, [], "none", lambda a: a, (4, 2), (2, 4), (2, 2, 4, 4))
    trial(rows, [(0, 1)], "(0,1)", lambda a: (a[0],), (4,), (4,), (4, 4))
    trial(rows, [(2, 0)], "(2,0)", lambda a: (a[0] % 2, a[1]), (2, 2), (2, 2), (2, 2, 2, 2))
    trial(rows, [(1, 0)], "(1,0)", lambda a: (a[1],), (2,), (2,), (2, 2))
    trial(rows, [(1, 0), (0, 1)], "(1,0),(0,1)", lambda a: (), (), (), ())
    print("PASS all five 64-point rows, common stars, individual slot swaps, both Smith forms")
