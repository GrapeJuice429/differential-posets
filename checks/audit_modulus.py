"""Finite stress tests of §§2,4–5,7–9. Does not stand in for the Lean proof."""

from itertools import product
from math import comb, lcm

if __name__ == "__main__":
    n = 0
    for h, d in product(range(3, 65), range(8, 97)):
        for N in range(1, d + 1):
            if d % N:
                continue
            M = lcm(6 * h, 12 * d * d, 2 * d * N * N)
            for r in [M, 7 * M]:
                assert r % h == r % (2 * d) == 0
                t = 1 + r // h
                u = r // (2 * d)
                assert t % 6 == 1 and u % (6 * d) == u % (N * N) == 0
                assert (d - 1) * u % 3 == 0
                x = (d - 1) * u // 3
                assert x % (2 * d * (d - 1)) == 0
                q = 3 * x + 2
                assert (q - 1 + u) == (1 + r // 2)
                assert q + 1 < 1 + r // 2 and x - 1 >= 2 * u - 3
                assert x + 1 + x + 2 * x // (d - 1) == 1 + r // 3
                assert (
                    q - 2 + 1 + (q - 2) // (d - 1) == q + 1 + (q - 2 * d) // (d - 1) == 1 + r // 2
                )
                assert ((6 * q - 1) - 11) % (N * N) == (2 * (q - 1) - 2) % (N * N) == 0
                ep = (
                    comb(3 * x + 1, 2)
                    - 2 * x // (d - 1) * comb(d - 1, 2)
                    - x // d * comb(2 * d, 2)
                )
                en = comb(3 * x + 2, 2) - (x + 1) - x // (2 * d) * comb(2 * d, 2)
                assert 2 * ep == x * (9 * x + 9 - 6 * d) and 2 * en == x * (9 * x + 8 - 2 * d)
                assert ep % comb(d, 2) == en % comb(d, 2) == 0
                assert ((3 * x + 1) * 3 * x // 2) % comb(d, 2) == 0
                n += 1
    print("PASS common modulus and ordinary/exceptional sign formulas", n)
    n = 0
    for d in range(8, 25):
        x = 2 * d * (d - 1)
        q = 3 * x + 2
        forbidden = set(range(2 * x + 2))
        for i in range(1, x + 2):
            forbidden.update([(i - 2) % q, i - 1])
        admissible = set(range(2 * x + 2, 3 * x + 1))
        assert len(admissible) == x - 1 and forbidden.isdisjoint(admissible)
        n += 1
    print("PASS no reserved matching shift conflicts", n)
    n = 0
    for k in range(3, 13):
        correction = 12 + 2 * k + k * (2 * k - 4) - 18 * (k - 2)
        assert correction == 2 * (k - 4) * (k - 6)
        if correction <= 0:
            assert k in [4, 5, 6]
            assert correction + 2 * k > 0 and correction + 2 * k - 6 > 0
        n += 1
    print("PASS mixed-order exceptional allocation cases", n)
    n = 0
    for h in range(3, 200001):
        t = h + 1 if h % 2 == 0 else h + (4 if h % 3 == 0 else 2)
        assert t > h and t % 2 == 1 and (h % 3 or t % 6 == 1)
        assert (h - 1) * t <= h * (t - 1) - 1 and h.bit_length() - 1 <= t - 2
        assert h * (t - 1) <= (h * h if h % 2 == 0 else h * (h + 3))
        n += 1
    print("PASS unpaired parameters and available slots", n)
    n = 0
    for r in range(8, 200001, 2):
        if r % 4 == 0:
            s = r // 2 + 2
            assert (
                s % 2 == 0 and 2 * (s - 1) == r + 2 and r + 1 - s == s - 3 and r * s // 2 % 2 == 0
            )
            if r % 8 == 0:
                assert (s + 1) * s // 2 % 2 == 1
                if r >= 16:
                    assert s + 4 <= r and {(s + j) * s // 2 % 4 for j in range(1, 5)} == set(
                        range(4)
                    )
        elif r != 10:
            t = r // 4
            assert t >= 3 and 4 * t + 2 == r
            assert r + 1 - (2 * t + 2) == 2 * t + 1 and r + 1 - (2 * t + 4) == 2 * t + 4 - 5
            assert 2 * t * (2 * t + 2) + 4 * (t + 1) == 4 * (t + 1) ** 2
        n += 1
    print("PASS binary rank and slot formulas", n)
