"""Check both exceptional residual graphs and all non-BKLO incidences by direct edge accounting."""

import numpy as np
from math import lcm, ceil
from itertools import combinations


def local(d, u):
    r = 2 * d * u
    x = (d - 1) * u // 3
    q = 3 * x + 2
    assert u % (6 * d) == 0
    # Separate residual graphs within + and - signs, 1 for each available pair.
    A = np.ones((q - 1, q - 1), dtype="int8") - np.eye(q - 1, dtype="int8")
    B = np.ones((q, q), dtype="int8") - np.eye(q, dtype="int8")
    D = np.ones((q, q), dtype="int8")  # opposite sign pairs
    degX = np.zeros(q, dtype="int64")
    degY = degX.copy()
    neighboursE = set()

    def remove(G, Gset):
        assert len(set(Gset)) == len(Gset)
        for a, b in combinations(Gset, 2):
            assert G[a, b] == G[b, a] == 1
            G[a, b] = G[b, a] = 0

    # q-1 positives aligned to index i-1, all degrees aligned with whole X.
    for i in range(1, x + 2):
        ys = [2 * i - 2, 2 * i - 1]
        remove(B, ys)
        D[np.ix_([0, i], ys)] = 0
        degX[[0, i]] += 1
        degY[ys] += 1
        neighboursE.add(i)
    P = np.arange(x + 2, q).reshape(-1, d - 1)
    for g in P:
        assert neighboursE.isdisjoint(g)
        neighboursE.update(g)
        remove(A, g - 1)
        degX[g] += 1
        degX[0] += 1
    assert neighboursE == set(range(1, q))
    for g in P.T.reshape(-1, 2 * d):
        remove(A, g - 1)
        degX[g] += 1
    for g in np.arange(2 * x + 2, q).reshape(-1, 2 * d):
        remove(B, g)
        degY[g] += 1
    assert set(A.sum(0)) == {3 * x, 3 * x - 3 * (d - 1)}
    assert set(B.sum(0)) == {3 * x, 3 * x - 2 * (d - 1)}
    assert A.sum() == x * (9 * x + 9 - 6 * d)
    assert B.sum() == x * (9 * x + 8 - 2 * d)
    for G in [A, B]:
        assert G.sum() % (d * (d - 1)) == 0
        assert (G.sum(axis=0) % (d - 1) == 0).all()
    # Charge each required K_d at each end by its degree contribution.
    degX[1:] += A.sum(axis=0) // (d - 1)
    degY += B.sum(axis=0) // (d - 1)
    degX += D.sum(axis=1)
    degY += D.sum(axis=0)
    assert degX[0] == 1 + r // 3
    assert set(degX[1:]) == set(degY) == {1 + r // 2}
    # Independent constructive replacement of the Hall step.
    shifts = list(range(2 * x + 2, 3 * x + 1))
    assert len(shifts) >= 2 * u - 3
    j = np.arange(q)
    for a in shifts[: 2 * u - 3]:
        y = (j + a) % q
        assert len(set(y)) == q and (D[j, y] == 1).all()
        D[j, y] = 0
    assert q + 1 < 1 + r // 2
    print(
        "d,u,r,x,q",
        d,
        u,
        r,
        x,
        q,
        "residual e+",
        int(A.sum() // 2),
        "e-",
        int(B.sum() // 2),
        "matchings",
        2 * u - 3,
    )


def oriented(n, a, b):
    # Provision two special stars by a union of factors independently.
    def paired(center, i):
        if i == n - 1:
            return center
        if i == center:
            return n - 1
        return (2 * center - i) % (n - 1)

    seen = set()
    for j in range(n):
        i = j
        while i not in seen:
            s = paired(a, i)
            t = paired(b, s)
            assert i != s and s != t
            seen.update([i, s])
            yield ((i, s), (s, t))
            i = t
        if i != j:
            assert j in seen
    assert len(seen) == n


def provision(N, E, d):
    h = N * E
    L = lcm(6 * h, 12 * d * d, 2 * d * N * N)
    s = 6
    r = L * ceil(max(h * (h + s + 4), d * (s + 6)) / L)
    t = 1 + r // h
    u = r // (2 * d)
    n = r - s
    q = (d - 1) * u + 2
    assert n - 1 >= (h - 1) * t and q < n // 2 and t % 6 == 1
    assert n * t * E // 2 % (N * N) == 0 and (6 * q - 1 - 11) % (N * N) == 0
    assert u % (6 * d) == 0 and u % (N * N) == 0
    # use arbitrary valid batch indices (0 and 1 for different signs)
    used = set()
    for i in range(3):
        fa = 2 + 2 * i
        fb = (0 if N == 2 else t) + 3 + 2 * i
        assert fa % t >= 2 and fb % t >= 2
        assert used.isdisjoint([fa, fb])
        used.update([fa, fb])
        tails = set()
        heads = set()
        for k, (plus, minus) in enumerate(oriented(n, fa, fb)):
            for j, (source, target) in enumerate([plus, minus]):
                if k < q - 1 + j:
                    assert source not in tails and target not in heads
                    tails.add(source)
                    heads.add(target)
        assert len(tails) == len(heads) == 2 * q - 1
    print(
        "provision N,h,d,r,t,n,q",
        N,
        h,
        d,
        r,
        t,
        n,
        q,
        "exceptional coefficient",
        (6 * q - 1) % (N * N),
    )


for d in (8, 9, 10, 11, 12, 15, 16):
    local(d, 6 * d)
for args in [(2, 4, 8), (3, 36, 9), (4, 16, 8), (5, 100, 10), (6, 36, 12)]:
    provision(*args)
