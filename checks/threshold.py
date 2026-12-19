#!/usr/bin/env python3
"""Independent Smith-form audit for all three threshold examples using python-flint.

Run without -O. Each example uses 44 rank-two vertices and 216 rank-three vertices.
"""
from itertools import combinations
from flint import fmpz_mat


def threshold8(omit):
    """Form the four-rank prefix directly from its omission choices."""
    lines, edges, stars = bottom(8)
    blocks = []
    for i, star in enumerate(stars):
        missing = edges[tuple(sorted((i, omit[i])))]
        live = [j for j in star if len(lines[j]) == 2 and j != missing]
        out = [j for j in star if j not in live]
        for k in range(5):
            for a, b in factor(6, k):
                blocks.append((live[a], live[b]) + ((out[k],) if k < 3 else ()))
        blocks.append(tuple(out))
        blocks.extend([(j, ) for j in out for _ in range(1 if j == missing else 5)])
    return 8, lines, blocks


def bottom(r):
    lines = list(combinations(range(r), 2)) + [(i,) for i in range(r) for _ in range(2)]
    edges = {e: i for i, e in enumerate(lines) if len(e) == 2}
    return lines, edges, [[j for j, L in enumerate(lines) if i in L] for i in range(r)]


def factor(n, j):
    return [(n-1, j)] + [((j+k) % (n-1), (j-k) % (n-1)) for k in range(1, n//2)]


def inc(rows, n):
    return fmpz_mat([[int(i in S) for i in range(n)] for S in rows])


def unit(n):
    return inc([(i,) for i in range(n)], n)


def snf(M):
    from collections import Counter
    D = M.snf()
    return Counter(int(D[i,i]) for i in range(min(M.nrows(), M.ncols())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to enable checks.')
    for name, omit in [('matching', [i^1 for i in range(8)]),
                        ('seven', [7]*7+[6]),
                        ('cycle', [(i+1)%8 for i in range(8)])]:
        r, lines, blocks = threshold8(omit)
        B, C = inc(lines,r), inc(blocks,len(lines))
        assert (r,len(lines),len(blocks))==(8,44,216)
        assert B.transpose()*B == 8*unit(8) + fmpz_mat([[1]*8]*8)
        assert C.transpose()*C == 8*unit(44) + B*B.transpose()
        K=24*unit(216)-C*C.transpose()
        a, b, c = snf(C), snf(C*C.transpose()), snf(K)
        assert c[0] == 1
        even = sum(v for key,v in c.items() if key and key % 2 == 0)
        factors = lambda d : sorted(i for i in d for _ in range(d[i]) if i > 1)
        expected = {'matching': ([2], [2,2], 173), 'seven': ([2], [4], 172),
                    'cycle': ([], [], 171)}[name]
        assert (factors(a), factors(b), even) == expected
        print(name, 'U2',a,'UD3',b,'critical',c,'critical 2-rank',even,flush=True)
    print('PASS. All full integer Smith forms agree with the stated results.')
