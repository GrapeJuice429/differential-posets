"""Independent stress test, using no source from the package or Lean evaluator.
Generate colored partitions by enumerating row-size vectors and taking
predecessors. Check polynomial and lift consequences against full FLINT Smith
forms. These finite tests check the interpretation of the general formulas.
"""

from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, pairwise, product
from math import factorial, gcd, prod

import flint
from flint import fmpz_mat as Mat
from flint import fmpz_poly as Poly
from flint import nmod_mat, nmod_poly


@cache
def partitions(n, limit):
    if n == 0:
        return [()]
    return [(k,) + v for k in range(1, min(n, limit) + 1) for v in partitions(n - k, k)]


@cache
def level(c, n):
    if c == 1:
        return [(shape,) for shape in partitions(n, n)]
    return [
        (shape,) + rest
        for a in range(n + 1)
        for shape in partitions(a, a)
        for rest in level(c - 1, n - a)
    ]


@cache
def down(d, n):
    c = len(d)
    dst = {a: i for i, a in enumerate(level(c, n - 1))}
    D = Mat(len(dst), len(level(c, n)))
    for j, shapes in enumerate(level(c, n)):
        for k, p in enumerate(shapes):
            for m, l in enumerate(p):
                if m + 1 < len(p) and l == p[m + 1]:
                    continue
                pp = p[:m] + ((l - 1,) if l > 1 else ()) + p[m + 1 :]
                D[dst[shapes[:k] + (pp,) + shapes[k + 1 :]], j] = d[k]
    return D


def I(n):
    m = Mat(n, n)
    for i in range(n):
        m[i, i] = 1
    return m


def snf(M):
    S = M.snf()
    return [int(S[i, i]) for i in range(M.nrows())]


def words(n, k):
    for downs in combinations(range(2 * k), k):
        if all(n + d >= 2 * i + 1 for i, d in enumerate(downs)):
            yield "".join("D" if j in downs else "U" for j in range(2 * k))


x = Poly([0, 1])


def poly(r, s):
    h = 0
    F = Poly([1])
    for letter in s:
        if letter == "D":
            F *= x + r * h
            h -= 1
        else:
            h += 1
    assert h == 0
    return F


def direct(d, n, s):
    m = n
    size = len(level(len(d), n))
    v = I(size)
    for letter in s:
        if letter == "D":
            if m == 0:
                return Mat(size, size)
            v = down(d, m) * v
            m -= 1
        else:
            m += 1
            v = down(d, m).transpose() * v
    assert m == n
    return v


def rem_matrix(P, Q):
    return Mat([[int((x**j * Q % P)[i]) for j in range(P.degree())] for i in range(P.degree())])


def block_factors(F, r, n, g):
    h = F - F(r * n)
    presentation = []
    for a in range(1, max(g) + 1):
        P = prod((x - r * j for j in range(n + 1) if g[n - j] >= a), start=Poly([1]))
        Q = h
        if a == 1:
            assert (P % (x - r * n)).is_zero() and (Q % (x - r * n)).is_zero()
            P = P // (x - r * n)
            Q = Q // (x - r * n)
        if P.degree() > 0:
            R = rem_matrix(P, Q)
            assert abs(int(R.det())) == abs(int(P.resultant(Q))) > 0
            presentation.append(R)
    # The block matrix has order p_n-1, including ones, no free factor.
    W = Mat(sum(g) - 1, sum(g) - 1)
    off = 0
    for R in presentation:
        for i, j in product(range(R.nrows()), repeat=2):
            W[off + i, off + j] = R[i, j]
        off += R.nrows()
    assert off == sum(g) - 1
    return snf(W) + [0]


def normal(F, k, r):
    # Newton interpolation of F on the arithmetic progression 0, r, ..., kr
    V = [int(F(r * j)) for j in range(k + 1)]
    C = []
    for i in range(k + 1):
        div, rem = divmod(V[0], r**i * factorial(i))
        assert rem == 0
        C.append(div)
        V = [b - a for a, b in pairwise(V)]
    assert min(C) >= 0 and C[-1] == 1
    return C


stats = Counter()


def check(d, n, terms):
    r = sum(v * v for v in d)
    p = [len(level(len(d), j)) for j in range(n + 1)]
    g = [1] + [b - a for a, b in pairwise(p)]
    S = sum((w * direct(d, n, s) for w, s in terms), Mat(p[n], p[n]))
    F = sum((w * poly(r, s) for w, s in terms), Poly([0]))
    M = I(p[n]) * int(F(r * n)) - S
    diag = snf(M)
    assert diag == block_factors(F, r, n, g), (d, n, terms)
    assert prod(diag[:-1]) * r**n * factorial(n) == prod(
        (int(F(r * n)) - int(F(r * j))) ** g[n - j] for j in range(n)
    )
    stats["Smith and order"] += 1
    if any(len(s) > 2 * n for _, s in terms):
        stats["overlong"] += 1
    if len(terms) == 1 and terms[0][0] == 1:
        s = terms[0][1]
        k = len(s) // 2
        C = normal(F, k, r)
        units = diag.count(1)
        if r > 1:
            assert units == (p[n - k] if k <= n else 0)
        if r == 1 and k < n:
            assert units >= p[n - k]
            if gcd(*C[1:k], int(F(n)) - C[0]) > 1:
                assert units == p[n - k]
                stats["interior equality"] += 1
        if r == 1 and k == n >= 2:
            assert diag[0] == gcd(*C[1 : k - 1], C[k - 1] + 1)
            stats["boundary gcd"] += 1
        if s == "D" * k + "U" * k and int(F(r * n)) > 1:
            t = snf(int(F(r * n)) * I(p[n - k]) - direct(d, n - k, "U" * k + "D" * k))
            eps = r == 1 and n == 2 * k and (k == 2 or k % 2 == 1)
            assert t.count(1) == (p[n - 2 * k] if 2 * k <= n else 0) - eps
            m = p[n] - 2 * p[n - k] + t.count(1)
            assert m >= 0 and diag == [1] * p[n - k] + [int(F(r * n))] * m + [
                int(F(r * n)) * v for v in t if v != 1
            ]
            stats["induced"] += 1
    for q in (2, 3, 5, 7, 11, 13):
        h = nmod_poly([int(a) for a in (F - F(r * n)).coeffs()], q)
        tot = 0
        for u in range(q):
            l = nmod_poly([-u, 1], q)
            vals = sorted([g[n - j] for j in range(n + 1) if (r * j - u) % q == 0], reverse=True)
            z = h
            for v in vals:
                if not (z % l).is_zero():
                    break
                z = z // l
                tot += v
        rank = nmod_mat(M.tolist(), q).rank()
        assert tot + rank == p[n] and tot == sum(v % q == 0 for v in diag)
        if h.is_zero():
            stats["zero modular polynomial"] += 1
        stats["modular"] += 1
    return diag


def weighted_singular():
    # Identical quadratic norm and gcd pairs, with no assumption of a unit weight.
    for a, b, maxn in [((2, 16), (8, 14), 4), ((1, 8), (4, 7), 4), ((1, 1, 7), (1, 5, 5), 3)]:
        assert gcd(*a) == gcd(*b)
        r = sum(j * j for j in a)
        assert sum(j * j for j in b) == r
        for n in range(maxn + 1):

            def calc(d, n=n, r=r, a=a):
                size = len(level(len(d), n))
                W = direct(d, n, "DU")
                polynomials = [
                    [],
                    [0],
                    [1],
                    [2],
                    [0, 1],
                    [0, -r, 1],
                    [-r * n, 1],
                    [1, 0, 2, -3],
                    [0, 0, 0, 0, 1],
                ]
                data = []
                for p in polynomials:
                    A = Mat(size, size)
                    for c in p[::-1]:
                        A = A * W + c * I(size)
                    t = snf(A)
                    if d == a:
                        stats["singular weighted" if t[-1] == 0 else "nonsingular weighted"] += 1
                    data.append(t)
                return data

            assert calc(a) == calc(b)


def concrete():
    # Degree lists follow from the order, class count and abelianization order.
    for n, auts, expected in [
        (16, [1, 15], [1] * 4 + [2] * 7),
        (8, [1, 3, 5, 7], [1] * 8 + [2, 2, 4]),
    ]:
        G = list(product(range(n), auts))

        def mul(x, y, n=n):
            return ((x[0] + x[1] * y[0]) % n, x[1] * y[1] % n)

        inv = {x: next(y for y in G if mul(x, y) == (0, 1)) for x in G}

        def conj(g, x, inv=inv, mul=mul):
            return mul(mul(g, x), inv[g])

        classes = {frozenset(conj(g, x) for g in G) for x in G}
        commutators = {mul(conj(g, x), inv[x]) for x, g in product(G, repeat=2)}
        while True:
            bigger = {mul(a, b) for a, b in product(commutators, repeat=2)}
            if bigger == commutators:
                break
            commutators = bigger
        n1 = len(G) // len(commutators)
        options = [
            [1] * n1 + list(t)
            for t in combinations_with_replacement(range(2, 6), len(classes) - n1)
            if n1 + sum(k * k for k in t) == len(G)
        ]
        assert len(classes) == 11 and len(G) == 32 and options == [expected]
        print("Cyclic factor", n, "class sizes", sorted(map(len, classes)), "degrees", options[0])
        assert check(tuple(expected), 2, [(1, "DUDU")]) == [1] + [32] * 9 + [2048] + [
            4096
        ] * 55 + [12288] + [393216] * 9 + [0]


def run():
    print("python-flint", flint.__version__)
    # Terms below list operators in execution order, starting with the rightmost letter.
    for d, top, maxk in [
        ((1,), 6, 5),
        ((1, 1), 3, 3),
        ((1, 2), 3, 3),
        ((2, 3), 3, 3),
        ((1, 1, 2), 2, 3),
    ]:
        for n in range(1, top + 1):
            for k in range(1, maxk + 1):
                for s in words(n, k):
                    check(d, n, [(1, s)])
            for a, b in [(6, 12), (3, 7), (4, 4), (1, 11)]:
                check(d, n, [(a, "DU"), (b, "UDUD"), (a, "UD")])
            for k in range(1, n + 1):
                if k > maxk:
                    check(d, n, [(1, "D" * k + "U" * k)])
            print("through", d, n, flush=True)
    assert check((1,), 7, [(1, "DUDU")]) == [1] * 9 + [12, 336, 11760, 70560, 4656960, 0]
    assert check((1,), 3, [(1, "UUUDDD")]) == [2, 912, 0]
    assert check((1,), 6, [(1, "DDDUUU")]) == [1] * 3 + [120] * 5 + [240, 109440, 0]
    assert check((1,), 4, [(1, "DDUU")]) == [1, 1, 12, 60, 0]
    check((1,), 8, [(1, "DDDDUUUU")])
    for n in (7, 8, 9, 10):
        check((1,), n, [(1, "DU" + "D" * (n - 1) + "U" * (n - 1))])
    weighted_singular()
    concrete()
    print("PASS", dict(stats))


if __name__ == "__main__":
    run()
