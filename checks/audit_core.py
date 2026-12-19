"""Exercise the midpoint construction with small ternary components and rank-four 2-torsion."""

from itertools import product, combinations, combinations_with_replacement
from math import prod
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form
import numpy as np


def sts(t):
    # Cyclic triangle designs from three-element difference families
    def coord(a):
        return min(a % t, (-a) % t)

    families = {
        frozenset((coord(a), coord(b), coord(a - b))): (0, a, b)
        for a, b in combinations(range(1, t), 2)
    }

    def dfs(tail):
        if not tail:
            return []
        for K, v in families.items():
            if len(K) == 3 and min(tail) in K and K <= tail:
                w = dfs(tail - K)
                if w is not None:
                    return [v] + w

    out = dfs(frozenset(range(1, t // 2 + 1)))
    assert out
    return [tuple((x + i) % t for x in f) for f in out for i in range(t)]


def core(mod, t):
    L = list(product(*(range(m) for m in mod)))
    zero = L[0]
    R = L[1:]
    h = len(L)
    r = h * (t - 1)
    rho = 1 + r // 2
    slots = r + 1
    assert t % 2 == 1 and t > h

    def add(a, b):
        return tuple((x + y) % m for x, y, m in zip(a, b, mod))

    opp = {a: tuple(-x % m for x, m in zip(a, mod)) for a in L}
    inv = {a for a in R if opp[a] == a}

    def triangles(left):
        if not left:
            return []
        a = min(left)
        for b in left - {a}:
            c = add(a, b)
            if c in left:
                out = triangles(left - {a, b, c})
                if out is not None:
                    return [(a, b, c)] + out

    spread = triangles(inv)
    assert spread is not None
    signs = {(a, opp[a]) for a in R if a < opp[a]}
    dead_count = t - h + 1
    sections = {(a, b, c) for a, b, c in spread}
    table = np.zeros((slots, slots), dtype="int8")
    counts = np.zeros(slots, dtype="int64")
    rel = set()

    def ident(a, i):
        return R.index(a) * t + i

    def take(block):
        row = sorted(block)
        for a, b in combinations(row, 2):
            assert a != b and table[a, b] == 0
            table[a, b] = 1
        for item in row:
            counts[item] += 1

    def lift(a, b):
        return (a + b) * pow(2, -1, t) % t

    def shifted(inds, y, z):
        idx = (z - y) % t
        if 1 <= idx <= dead_count:
            inds.append((h - 1) * t + idx - 1)
        take(inds)

    for i in range(t):
        take([ident(a, i) for a in R])
    rel.add((1,) * (h - 1))
    for a in R:
        for i, j in product(range(t), repeat=2):
            b = opp[a]
            if i == j or (a, i) > (b, j):
                continue
            row = [ident(a, i), ident(b, j)]
            if (a, b) in signs:
                shifted(row, i, j)
            else:
                take(row)
        rel.add(tuple((1 if a == z else 0) + (1 if opp[a] == z else 0) for z in R))
    design = sts(t) if h % 3 == 0 else []
    for a, b, c in combinations_with_replacement(R, 3):
        if add(add(a, b), c) != zero:
            continue
        rel.add(tuple((a, b, c).count(z) for z in R))
        if a == c:
            for D in design:
                take([ident(a, i) for i in D])
        else:
            if b == c:
                a, c = c, a
            sec = next((s for s in sections if set(s) == {a, b, c}), None)
            if sec:
                a, b, c = sec
            for i, j in product(range(t), repeat=2):
                if i == j or (a == b and i > j):
                    continue
                row = [ident(a, i), ident(b, j), ident(c, lift(i, j))]
                if sec:
                    shifted(row, i, j)
                else:
                    take(row)
    take(range((h - 1) * t, slots))
    assert int(table.sum()) == slots * r // 2
    assert set(counts[: (h - 1) * t]) == {rho}
    assert set(counts[(h - 1) * t :]) == {1 + t * (len(signs) + len(spread))}
    assert max(counts[(h - 1) * t :]) < rho
    D = smith_normal_form(Matrix(list(rel)), domain=ZZ)
    finite = [abs(int(z)) for z in D.diagonal() if abs(z) != 1]
    assert prod(finite) == h
    print(
        "A",
        mod,
        "t",
        t,
        "r",
        r,
        "spread",
        len(spread),
        "STS triples",
        len(design),
        "Smith",
        finite,
        flush=True,
    )


for M, t in [
    ((3,), 7),
    ((2, 2), 5),
    ((5,), 7),
    ((5, 5), 27),
    ((7,), 9),
    ((3, 3), 13),
    ((2, 2, 3), 13),
    ((2, 2, 2, 2), 17),
    ((3, 3, 3), 31),
    ((6, 6), 37),
]:
    core(M, t)
