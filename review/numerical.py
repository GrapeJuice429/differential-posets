from math import comb, lcm
import numpy as np
import itertools as it


def tours():
    count = 0
    for m in range(3, 128, 2):
        points = {None, *range(m)}

        def F(j):
            return {frozenset({None, j % m})} | {
                frozenset({(j - i) % m, (j + i) % m}) for i in range(1, m // 2 + 1)
            }

        for j in range(m):
            seq = [None, j] + [(j + k) % m for i in range(2, m, 2) for k in (i, -i)]
            assert len(seq) == len(set(seq)) == m + 1 and set(seq) == points
            walk = {frozenset(p) for p in zip(seq, seq[1:] + [None])}
            assert F(j).isdisjoint(F(j + 1)) and walk == F(j) | F(j + 1)
            # Verify the sum-color reindexing used for reserve labels.
            inv2 = (m + 1) // 2
            seq = [None] + [x * inv2 % m for x in seq[1:]]
            for i, (x, y) in enumerate(zip(seq, seq[1:] + [None])):
                color = (2 * y if x is None else 2 * x if y is None else x + y) % m
                assert color == (j + i % 2) % m
            count += 1
    print(
        f"Both tours verified for {count} centers over every even size from 4 to 128."
    )


def graphs():
    cases = 0
    for d in range(3, 14):
        for h in range(1, 4):
            x = 2 * d * (d - 1) * h
            for signed in (1, -1):
                total = 3 * x + (1 if signed > 0 else 2)
                deg = [total - 1] * total
                omitted = set()

                def drop(group):
                    for i, j in it.combinations(group, 2):
                        assert i < j < total and (i, j) not in omitted
                        omitted.add((i, j))
                        deg[i] -= 1
                        deg[j] -= 1

                if signed > 0:
                    cell = 2 * d * (d - 1)
                    for k in range(0, 2 * x, cell):
                        for row in range(2 * d):
                            start = k + row * (d - 1)
                            drop(range(start, start + d - 1))
                        for c in range(d - 1):
                            drop(range(k + c, k + cell, d - 1))
                    assert deg == [3 * x - 3 * (d - 1)] * (2 * x) + [3 * x] * (x + 1)
                    expect = x * (9 * x + 9 - 6 * d)
                else:
                    for k in range(0, x, 2 * d):
                        drop(range(k, k + 2 * d))
                    for k in range(x, total, 2):
                        drop([k, k + 1])
                    assert deg == [3 * x - 2 * (d - 1)] * x + [3 * x] * (2 * x + 2)
                    expect = x * (9 * x + 8 - 2 * d)
                assert sum(deg) == expect == total * (total - 1) - 2 * len(omitted)
                assert (
                    all(a % (d - 1) == 0 for a in deg) and expect % (d * (d - 1)) == 0
                )
                cases += 1
    print(f"Checked {cases} explicit residual graphs by deleting the prescribed pairs.")
    assert lcm(6 * 64, 12 * 8**2, 2 * 8 * 2**2) == 768


def forms():
    # Construct Young branching directly by following single-box additions.
    def next_rank(parts, d):
        edges = []
        target = {}
        for a, lam in enumerate(parts):
            for k, w in enumerate(d):
                g = lam[k]
                for j, x in enumerate(g + (0,)):
                    if j and g[j - 1] <= x:
                        continue
                    changed = g[:j] + (x + 1,) + g[j + 1 :]
                    mu = lam[:k] + (changed,) + lam[k + 1 :]
                    edges.append((target.setdefault(mu, len(target)), a, w))
        return list(target), tuple(np.array(q) for q in zip(*edges))

    def modrank(matrix, p):
        a = matrix % p
        rank = 0
        for j in range(a.shape[1]):
            nz = np.flatnonzero(a[rank:, j])
            if len(nz) == 0:
                continue
            i = rank + nz[0]
            a[[i, rank]] = a[[rank, i]]
            v = a[rank:, j:].copy()
            a[rank + 1 :, j:] = (
                v[1:] - np.outer(v[1:, 0], v[0] * pow(int(v[0, 0]), -1, p))
            ) % p
            rank += 1
            if rank == a.shape[0]:
                break
        return rank

    trials = zero = high = 0
    for d, nmax in [
        ((1,), 6),
        ((1, 1), 5),
        ((1, 1, 1), 4),
        ((1, 1, 2), 4),
        ((1, 1, 1, 1, 2), 3),
    ]:
        r = sum(x * x for x in d)
        levels = [[tuple(() for _ in d)]]
        edges = []
        dims = [np.ones(1, dtype=np.int64)]
        for j in range(nmax + 3):
            L, E = next_rank(levels[-1], d)
            levels.append(L)
            edges.append(E)
            f = np.zeros(len(L), dtype=np.int64)
            np.add.at(f, E[0], dims[-1][E[1]] * E[2])
            dims.append(f)
        sizes = [len(l) for l in levels]
        for n in range(1, nmax + 1):
            P = sizes[n]
            trivial = levels[n].index(((n,),) + tuple(() for _ in d[1:]))
            assert dims[n][trivial] == 1
            words = []
            for k in range(1, 4):
                for ups in it.combinations(range(2 * k), k):
                    m = n
                    M = np.eye(P, dtype=np.int64)
                    co = [1]
                    for step in range(2 * k):
                        if step in ups:
                            dest, src, w = edges[m]
                            m += 1
                        elif m == 0:
                            break
                        else:
                            z = r * (m - n)
                            co = [a * z + b for a, b in zip(co + [0], [0] + co)]
                            m -= 1
                            src, dest, w = edges[m]
                        out = np.zeros((sizes[m], P), dtype=np.int64)
                        np.add.at(out, dest, M[src, :] * w[:, None])
                        M = out
                    else:
                        assert m == n
                        # Compute the dimension from the actual character at the identity.
                        dim = int(dims[n] @ M[:, trivial])
                        assert dim == sum(a * (r * n) ** i for i, a in enumerate(co))
                        N = dim * np.eye(P, dtype=np.int64) - M
                        assert not np.any(dims[n] @ N)
                        # Project the image of ALL columns to an integral basis of R_0.
                        co[0] -= dim
                        words.append(
                            (np.delete(N, trivial, axis=0), co + [0] * (4 - len(co)))
                        )
            tests = words + [
                (a * M + b * N, [a * x + b * y for x, y in zip(f, g)])
                for t, (M, f) in enumerate(words)
                for a, b in [(1, 1), (5, 7), (210, 0)]
                for N, g in [words[-(t + 3) % len(words)]]
            ]
            for N, h in tests:
                for p in (2, 3, 5, 7, 11):
                    L = 0
                    for u in range(p):
                        e = next(
                            (
                                i
                                for i in range(len(h))
                                if sum(
                                    h[j] * comb(j, i) * u ** (j - i)
                                    for j in range(i, len(h))
                                )
                                % p
                                != 0
                            ),
                            n + 1,
                        )
                        gaps = [
                            sizes[n - j] - (sizes[n - j - 1] if j < n else 0)
                            for j in range(n + 1)
                            if r * j % p == u
                        ]
                        L += sum(sorted(gaps, reverse=True)[:e])
                    got = P - 1 - modrank(N, p)
                    assert got + 1 == L, (d, n, h, p, got, L)
                    if all(a % p == 0 for a in h):
                        assert L == P
                        zero += 1
                    if any(h[n + 1 :]):
                        high += 1
                    trials += 1
    print(
        f"Checked {trials} modular dimensions by direct branching, including {zero} zero reductions, {high} with degree above rank."
    )


if __name__ == "__main__":
    tours()
    graphs()
    forms()
