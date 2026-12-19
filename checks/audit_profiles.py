"""Exhaustive local checks for necessary bounds. No enumeration of all differential posets."""

from itertools import combinations_with_replacement, product
from collections import Counter
from fractions import Fraction


def tuples(k, b):
    for n in range(1, b + 1):
        for v in combinations_with_replacement(range(k), n):
            freq = Counter(v)
            yield tuple(freq[j] for j in range(k))


def single(r, p):
    seen = 0
    for counts in tuples(p - 1, r - 1):
        if sum((i + 1) * m for i, m in enumerate(counts)) % p:
            continue
        seen += 1
        s = sum(counts)
        O = sum(x * y for x, y in zip(counts, counts[::-1]))
        L = s * (r + 3 - s) - O
        if r == 9:
            assert 2 * L >= 3 * s * (8 - s)
            if 2 * L == 3 * s * (8 - s) and s == 8:
                assert counts == (4, 4)
        elif r == 10:
            assert L >= s * (9 - s) and L > 0
        else:
            if L < 0:
                assert sorted(counts) == [0] * 8 + [5] * 2 and L == -10
            else:
                assert L >= s * (10 - s) and L > 0
                if s >= 5:
                    assert 17 * L - 11 * s * (10 - s) >= 51
    print("odd scalar zero-sum profiles", r, p, seen)


def vectors(p):
    V = list(product(range(p), repeat=2))[1:]
    D = [(0, 1)] + [(1, a) for a in range(p)]
    # For each projection, its scalar-active pair needs endpoint valence at least 6 or 5.
    seen = taken = 0
    for c in tuples(len(V), 11):
        if any(sum(m * x[i] for m, x in zip(c, V)) % p for i in range(2)):
            continue
        seen += 1
        s = sum(c)
        occ = [sum(m for m, (a, b) in zip(c, V) if (a * x + b * y) % p == 0) for x, y in D]
        required = set()
        for j, x in enumerate(occ):
            if 0 < s - x < (6 if p == 2 else 5):
                required.update(k for k in range(len(D)) if k != j)
        if sum(occ[k] for k in required) > 11 - s:
            continue
        taken += 1
        pure = max(occ) == s
        if p == 3:
            O = sum(x * c[V.index(((-i) % p, (-j) % p))] for x, (i, j) in zip(c, V))
            J = s * (23 - s) - 3 * O
            if not pure or s <= 9:
                assert J >= 6
            elif s == 10:
                assert J >= -20
            else:
                assert J >= -36
        if p == 2:
            if pure:
                assert s % 2 == 0 and s <= 10
            else:
                if s == 11:
                    assert sorted(occ) in ([1, 5, 5], [3, 3, 5])
                for j, m in enumerate(occ):
                    assert s + m <= 16
                    if s + m == 16:
                        assert (s, m) == (11, 5) or (
                            (s, m) == (9, 7) and sum(occ[k] for k in required) == 2
                        )
    print("F_%d^2 zero-sum profiles" % p, seen, "after forced nonpairs", taken)


def mixed():
    # C6 via residues 1=(1,+),2=(0,-),3=(1,0),4=(0,+),5=(1,-).
    prof = []
    for c in tuples(5, 11):
        if sum((i + 1) * m for i, m in enumerate(c)) % 6:
            continue
        a, b, A, e, f = c
        B = b + e
        C = a + f
        d = a - f
        if not C:
            continue
        prof.append((A, B, C, d))
    print("joint C6 profiles with mixed label", len(prof))
    for k in range(3, 10):
        opt = {}
        for A, B, C, d in prof:
            s = A + C
            t = B + C
            h = 11 - A - B - C
            compulsory = (A if s < 6 else 0) + (B if t < 5 else 0)
            if h < k - 2 + compulsory:
                continue
            cost = 2 * C * (k - 2) + A + Fraction(d * d, C) + 2 * compulsory
            opt[s] = min(opt.get(s, 10**6), cost)
        data = {0: 0}
        for i in range(k):
            fresh = {}
            for X, D in data.items():
                for s, value in opt.items():
                    fresh[X + s] = min(fresh.get(X + s, 10**6), D + value)
            data = fresh
        delta = min(
            (a - 18 * (k - 2) for b, a in data.items() if b >= 12 + 2 * k), default=None
        )
        print("C6 nonpair size", k, "least available excess", delta)
        assert delta is None or delta > 0
    # Check exact cost-three covers with a pure ternary neighbour of a mixed line.
    for g in (1, 5):
        for j in range(1, 4):
            for neigh in combinations_with_replacement(range(1, 6), j):
                if (g + sum(neigh)) % 6:
                    continue
                cost = sum(3 if x + g == 6 else (1 if x % 2 else 2) for x in neigh)
                assert cost >= 3
                if cost == 3 and 3 not in neigh and any(not x % 2 for x in neigh):
                    assert sorted(neigh) == sorted([g, (-2 * g) % 6])


def lifting():
    for a, b, d in tuples(3, 11):
        if (a - b + 2 * d) % 4:
            continue
        s = a + b
        if not s:
            continue
        assert 2 * s * (11 - s - d) + (a - b) ** 2 > 0
    for g in (1, 3):
        for j in range(1, 4):
            for neigh in combinations_with_replacement(range(1, 4), j):
                if (g + sum(neigh)) % 4:
                    continue
                assert sum(3 if x + g == 4 else (1 if x % 2 else 2) for x in neigh) >= 3
    print("C4 local lift exclusions checked")


for r, p in ((9, 3), (10, 5), (11, 11)):
    single(r, p)
for p in (2, 3):
    vectors(p)
mixed()
lifting()
