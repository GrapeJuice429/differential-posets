"""Build down maps by deleting boxes and test complete operator products independently."""

from collections import Counter
from flint import fmpz_mat
from functools import cache
from random import Random
from math import gcd, factorial
import critical as submitted

rng = Random(5172803)
counts = Counter()


@cache
def partitions(n, cap):
    if n == 0:
        return ((),)
    return tuple((a,) + r for a in range(1, min(n, cap) + 1) for r in partitions(n - a, a))


@cache
def shapes(c, n):
    if c == 0:
        return ((),) if n == 0 else ()
    return tuple(
        (first,) + rest
        for j in range(n + 1)
        for first in partitions(j, j)
        for rest in shapes(c - 1, n - j)
    )


@cache
def down(weights, n):
    b = shapes(len(weights), n)
    idx = {v: i for i, v in enumerate(shapes(len(weights), n - 1))}
    d = fmpz_mat(len(idx), len(b))
    for col, s in enumerate(b):
        for i, part in enumerate(s):
            # remove from the last row with this size
            for a in set(part):
                tail = list(part)
                tail.remove(a)
                if a > 1:
                    tail.append(a - 1)
                tail.sort(reverse=True)
                v = s[:i] + (tuple(tail),) + s[i + 1 :]
                d[idx[v], col] = weights[i]
    return d


@cache
def identity(q):
    m = fmpz_mat(q, q)
    for i in range(q):
        m[i, i] = 1
    return m


def smith(m):
    a = m.snf()
    return tuple(abs(int(a[i, i])) for i in range(a.nrows()))


def word_matrix(weights, n, word):
    ans = identity(len(shapes(len(weights), n)))
    h = n
    for x in word[::-1]:
        if x == "D":
            assert h > 0
            ans = down(weights, h) * ans
            h -= 1
        else:
            h += 1
            ans = down(weights, h).transpose() * ans
    assert h == n
    return ans


def degree_vector(weights, n):
    ans = identity(1)
    for i in range(n):
        ans = down(weights, i + 1).transpose() * ans
    return ans


def expanded(a):
    return (
        (1,) * a["units"]
        + tuple(k for k, m in a["finite"] for _ in range(m))
        + (0,) * a["free"]
    )


def linear_comb(weights, n, terms):
    q = len(shapes(len(weights), n))
    M = fmpz_mat(q, q)
    for k, w in terms:
        M += k * word_matrix(weights, n, w)
    v = degree_vector(weights, n)
    d = int((M * v)[0, 0]) // int(v[0, 0])
    assert M * v == d * v
    sn = smith(d * identity(q) - M)
    r = sum(z * z for z in weights)
    got = submitted.critical(r, n, [f"{k}*{w}" for k, w in terms], len(weights))
    assert d == got["dimension"] and sn == expanded(got), (weights, n, terms, sn, expanded(got))
    counts["full Smith comparisons"] += 1
    if max(len(w) // 2 for _, w in terms) > n:
        counts["with k>n"] += 1
    if gcd(*(k for k, _ in terms)) > 1:
        counts["nonprimitive sums"] += 1
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41):
        assert submitted.modular_nullity(r, got["weights"], got["h"], p) == sum(
            x % p == 0 for x in sn
        )
        counts["nullities"] += 1


def random_word(n, k, high):
    while True:
        a = list("DU" * k)
        rng.shuffle(a)
        h = n
        for x in a:
            h += 1 if x == "U" else -1
            if not 0 <= h <= high:
                break
        else:
            return "".join(reversed(a))


def mixed():
    for weights, last, high, reps in [
        ((1,), 9, 12, 40),
        ((1, 1), 5, 7, 16),
        ((3, 2), 4, 6, 14),
        ((4, 3), 4, 6, 14),
        ((3, 1, 1), 4, 6, 12),
        ((6, 10, 15), 3, 5, 10),
        ((1, 2, 2, 1, 1), 2, 4, 10),
    ]:
        for n in range(1, last + 1):
            for h in range(reps):
                mult = (1, 2, 6, 13)[h % 4]
                terms = [
                    (mult * rng.randint(1, 10), random_word(n, rng.randint(1, 11), high))
                    for _ in range(rng.randint(1, 4))
                ]
                linear_comb(weights, n, terms)
        print("Mixed tests through", weights, last, counts, flush=True)


def weighted():
    # Same sum of squares, gcd, number of colors. Include nonprimitive tuples and many singular Q.
    for w, v, last in [
        ((1, 8), (4, 7), 5),
        ((2, 16), (8, 14), 5),
        ((1, 2, 6), (3, 4, 4), 4),
        ((2, 4, 12), (6, 8, 8), 4),
    ]:
        r = sum(x * x for x in w)
        assert r == sum(x * x for x in v) and gcd(*w) == gcd(*v)
        for n in range(1, last + 1):
            X, Y = (down(u, n).transpose() * down(u, n) for u in (w, v))
            I = identity(X.nrows())
            for q in (
                [0],
                [1],
                [13, 2, 9],
                [-7, 4, -3, 1],
                [0, 1],
                [-r, 1],
                [-r * n, 1],
                [0, -r * n, 1],
                [0, 0, 1],
                [r * r, -2 * r, 1],
            ):

                def value(A):
                    result = 0 * I
                    for f in q[::-1]:
                        result = A * result + f * I
                    return result

                assert smith(value(X)) == smith(value(Y)), (w, v, n, q)
                counts["matched Q(UD) pairs"] += 1
    print("Weighted", counts, flush=True)


def correction():
    for weights, last in [
        ((1,), 11),
        ((1, 1), 5),
        ((2, 3), 5),
        ((1, 1, 2), 4),
        ((6, 10, 15), 3),
    ]:
        r = sum(x * x for x in weights)
        c = len(weights)

        def p(n):
            return len(shapes(c, n)) if n >= 0 else 0

        for n in range(1, last + 1):
            for k in range(1, n + 1):
                d = r**k * factorial(n) // factorial(n - k)
                if d <= 1:
                    continue
                X = identity(p(n - k))
                for h in range(n - k + 1, n + 1):
                    X = down(weights, h).transpose() * X
                upper = smith(d * identity(p(n)) - X * X.transpose())
                lower = smith(d * identity(p(n - k)) - X.transpose() * X)
                u = lower.count(1)
                assert u == p(n - 2 * k) - int(
                    r == 1 and n == 2 * k and (k % 2 == 1 or k == 2)
                ), (weights, n, k, lower)
                expected = (
                    (1,) * p(n - k)
                    + (d,) * (p(n) - 2 * p(n - k) + u)
                    + tuple(d * e for e in lower if e > 1)
                    + (0,)
                )
                assert expected == upper, (weights, n, k, upper, lower)
                counts["upper and lower Smith pairs"] += 1
    print("Corrected conjecture", counts, flush=True)


def boundary():
    # Enumerate all distinct normal forms with multiplicities generated by the noncommutative recurrence.
    # D*(U^a D^b) = U^a D^(b+1)+ a U^(a-1) D^b.
    def normal(w):
        T = Counter({(0, 0): 1})
        for z in w[::-1]:
            out = Counter()
            for (a, b), x in T.items():
                if z == "U":
                    out[a + 1, b] += x
                else:
                    out[a, b + 1] += x
                    if a:
                        out[a - 1, b] += x * a
            T = out
        return tuple(T[i, i] for i in range(len(w) // 2 + 1))

    from itertools import combinations

    for k in range(2, 10):
        seen = set()
        d = identity(len(shapes(1, k)))
        G = [d] + [word_matrix((1,), k, "U" * i + "D" * i) for i in range(1, k + 1)]
        for combo in combinations(range(2 * k), k):
            w = "".join("U" if j in combo else "D" for j in range(2 * k))
            C = normal(w)
            counts["boundary words"] += 1
            if C in seen:
                continue
            seen.add(C)
            dim = sum(x * factorial(k) // factorial(k - i) for i, x in enumerate(C))
            M = dim * d
            for x, g in zip(C, G):
                M -= x * g
            common = gcd(*(int(x) for x in M.entries()))
            expected = gcd(*C[1:-2], C[-2] + 1)
            assert common == expected, (k, w, C, common, expected)
            counts["boundary normal forms"] += 1
    print("Boundary", counts, flush=True)


if __name__ == "__main__":
    correction()
    mixed()
    weighted()
    boundary()
    assert counts["upper and lower Smith pairs"] == 111
    assert counts["full Smith comparisons"] == 650
    assert counts["nullities"] == 8450
    assert counts["matched Q(UD) pairs"] == 180
    assert counts["boundary words"] == 66194
    assert counts["boundary normal forms"] == 2813
    huge = submitted.critical(2**1024, 14, ["UD"])
    assert len(submitted.decimal(huge["size"])) > 4300
    assert submitted.decimal(10**5000 + 7) == "1" + 4999 * "0" + "7"
    print("Large integer output passed.")
