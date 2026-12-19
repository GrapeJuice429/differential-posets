"""Stress-test the kernel bounds, cross-pair replacement and square-rank extensions."""

from fractions import Fraction as F
from math import comb, factorial, sqrt, log, floor, isqrt
from itertools import combinations
from collections import Counter
from audit_tables import reflect, check

# Independent coefficient checks by direct involution sums with integer scaling.
nmax = 180
total = 0
totpow = 0
for r in range(1, 25):
    c = []
    for n in range(nmax + 1):
        pairs = sum(
            factorial(n) * r ** (n - j) // (2**j * factorial(j) * factorial(n - 2 * j))
            for j in range(n // 2 + 1)
        )
        c.append(F(pairs * pairs, r**n * factorial(n)))
    b = c
    for k in range(0, r + 1):
        s = F(0)
        for n in range(nmax + 1):
            assert b[n] >= 0 and b[n] > n // 2 - 1
            if n >= 2:
                assert (
                    n * (b[n] - b[n - 2])
                    == 2 * r * s + (r - k) * b[n - 1] + (2 * r - k - 1) * b[n - 2]
                )
                s += b[n - 2]
            t = isqrt(r * n // 5) - r
            if t >= 0:
                assert b[n] >= 5**t
                totpow += 1
            total += 1
        if r == k == 1:
            assert all(b[n + 3] - b[n] >= F(7, 15) for n in range(1, nmax - 2))
            assert all(
                b[n + d] >= b[n]
                for d in range(2, nmax + 1)
                if d != 3
                for n in range(nmax - d + 1)
            )
        b = [b[0]] + [y - x for x, y in zip(b, b[1:])]
print("Explicit kernel cases", total, "eligible growth thresholds", totpow)


# Unformalised square rank modification at every r >= 2, isolated blocks over a single a.
def moments(rows):
    return (
        Counter(x for row in rows for x in row),
        Counter(edge for row in rows for edge in combinations(sorted(row), 2)),
    )


for r in range(2, 49):
    before = []
    after = []
    for j in range(r):
        private = list(range(r * j + 1, r * j + r + 1))
        a, b = private[: r // 2], private[r // 2 :]
        before += (
            [[0] + private, [0]] + [[x] for x in a for _ in b] + [[y] for y in b for _ in a]
        )
        after += [[0] + a, [0] + b] + [[x, y] for x in a for y in b]
    assert moments(before) == moments(after)
    assert len(before) - len(after) == r * (r * r // 4)
print("Cross pair trades 47 parameters")
# Exact recurrences through square 50, taking all orders at & above minimal relevant t.
count = 0
for r in range(1, 25):
    p = [1, r]
    t = 3
    if r > 1:
        alpha = (r + sqrt(r * r + 4)) / 2
        t = floor(log(r * (r * r // 4) / alpha**3) / log(1 - 1 / alpha)) + 1
        assert t > r
        if r == 3:
            assert t == 5
    for n in range(2, 2501):
        x = r * p[-1] + p[-2]
        if n >= 16 and isqrt(n) ** 2 == n:
            x -= p[-5] if r == 1 else r * (r * r // 4) * p[-3]
        p.append(x)
        assert x >= p[-2]
        if n >= 16 and isqrt(n) ** 2 == n:
            if r == 1:
                assert p[n] - 3 * p[n - 1] + 3 * p[n - 2] - p[n - 3] == p[n - 6] - p[n - 5] < 0
            if isqrt(n) >= 30:
                for k in range(t, t + 10):
                    v = sum((-1) ** i * comb(k, i) * p[n - i] for i in range(k + 1))
                    assert v < 0, (r, k, n)
                    count += 1
print("Square signs", count)
# Test full rank-1 modified incidences at squares 16 and 25.
P = [[()], [(0,)]]
for n in range(2, 26):
    new = reflect(P, 1)
    if n in (16, 25):
        # y=s(a) indexed by |P_{n-6}|+a. Its reflection y* in n−2 has index y.
        selected = list(range(len(P[n - 6]), len(P[n - 6]) + len(P[n - 5])))
        toremove = set(selected)
        extra = []
        for idx in selected:
            assert len(P[n - 2][idx]) == 2
            row = new[idx]
            assert len(row) == 3
            extra.extend(combinations(row, 2))
            for x in row:
                assert len(P[n - 2]) + x not in toremove
                assert new[len(P[n - 2]) + x] == (x,)
                toremove.add(len(P[n - 2]) + x)
        new = [block for index, block in enumerate(new) if index not in toremove] + extra
    P.append(new)
check(P, 1)
