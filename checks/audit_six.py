"""Independent arithmetic and pair check for TeX §4. No clique-existence claim."""

from collections import Counter
from itertools import combinations
from math import comb


def check(d, u):
    assert d >= 8 and u % (6 * d) == 0
    r = 2 * d * u
    x = (d - 1) * u // 3
    q = 3 * x + 2
    rho = 1 + d * u
    assert x % (2 * d * (d - 1)) == 0
    assert 2 * (q - 1) + (2 * u - 1) == r + 1
    assert 2 * q + (2 * u - 3) == r + 1
    assert q - 1 + u == rho and q < rho and comb(q - 1, 2) % comb(d, 2) == 0
    assert 2 * u - 1 <= q - 1
    used = set()
    occ = Counter()
    same = Counter()
    cross = Counter()
    forbidden = set()

    def block(*vertices):
        assert all(0 <= i < 2 * q for i in vertices)
        assert len(set(vertices)) == len(vertices)
        assert sum(1 if i < q else -1 for i in vertices) % d == 0
        occ.update(vertices)
        for i, j in combinations(sorted(vertices), 2):
            key = 2 * q * i + j
            assert key not in used
            used.add(key)
            if i < q <= j:
                cross.update((i, j))
                if len(vertices) > 2:
                    forbidden.add((j - q - i) % q)
            else:
                same.update((i, j))

    for i in range(1, x + 2):
        block(0, i, q + 2 * i - 2, q + 2 * i - 1)
    for j in range(2 * x + 2, q):
        block(0, q + j)
    for i in range(x + 2, q, d - 1):
        block(0, *range(i, i + d - 1))
    for c in range(d - 1):
        for i in range(x + 2, q, 2 * d * (d - 1)):
            block(*range(i + c, i + c + 2 * d * (d - 1), d - 1))
    for i in range(q + 2 * x + 2, 2 * q, 2 * d):
        block(*range(i, i + 2 * d))
    assert cross[0] == q and same[0] == q - 1 and occ[0] == 1 + r // 3
    assert set(range(2 * x + 2, 3 * x + 1)).isdisjoint(forbidden)
    assert 3 * x - (2 * x + 2) + 1 == x - 1 >= 2 * u - 3 and q + 1 < rho
    degrees1 = [q - 1 - same[i] for i in range(1, q)]
    degrees2 = [q - 1 - same[i] for i in range(q, 2 * q)]
    assert set(degrees1) == {3 * x, 3 * x - 3 * (d - 1)}
    assert set(degrees2) == {3 * x, 3 * x - 2 * (d - 1)}
    assert sum(degrees1) == x * (9 * x + 9 - 6 * d)
    assert sum(degrees2) == x * (9 * x + 8 - 2 * d)
    assert sum(degrees1) % (d * (d - 1)) == 0 and sum(degrees2) % (d * (d - 1)) == 0
    for i, deg in enumerate(degrees1 + degrees2, start=1):
        assert deg % (d - 1) == 0
        assert occ[i] + q - cross[i] + deg // (d - 1) == rho
    for N in range(1, d + 1):
        if d % N or u % (N * N):
            continue
        assert 2 * (q - 1) % (N * N) == 2 % (N * N)
        assert (6 * q - 1) % (N * N) == 11 % (N * N)
    return 2 * q, len(used)


if __name__ == "__main__":
    tests = vertices = pairs = 0
    for d in [8, 9, 10, 11, 12, 13, 15, 16, 18, 20, 24]:
        for m in [1, 2, 3]:
            v, p = check(d, 6 * d * m)
            print(f"PASS d={d} u={6 * d * m} active_vertices={v} explicit_block_pairs={p}")
            tests += 1
            vertices += v
            pairs += p
    print(
        f"PASS all {tests} cases. Checked {vertices} active vertices and {pairs} explicit block pairs before residual clique designs."
    )
