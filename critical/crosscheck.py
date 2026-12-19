#!/usr/bin/env python3
"""Test against direct Young branching and integer Smith forms. Requires python-flint."""
from itertools import combinations
from collections import Counter
from random import Random
from flint import fmpz_mat

from critical import critical, modular_nullity, require


def branch(r, top, weights=None):
    """Construct Y^r from box additions with no rank, spectrum or Smith formulas."""
    weights = weights or [1]*r
    levels = [[((),)*r]]
    up = []
    dimensions = [fmpz_mat([[1]])]
    for _ in range(top):
        next_level = {}
        edges = []
        for i, shapes in enumerate(levels[-1]):
            for color, shape in enumerate(shapes):
                for row, size in enumerate(shape+(0,)):
                    if row > 0 and size == shape[row-1]:
                        continue
                    new = shape[:row]+(size+1,)+shape[row+1:]
                    target = shapes[:color]+(new,)+shapes[color+1:]
                    j = next_level.setdefault(target, len(next_level))
                    edges.append((j, i, weights[color]))
        mat = fmpz_mat(len(next_level), len(levels[-1]))
        for j, i, weight in edges:
            mat[j, i] = weight
        levels.append(list(next_level))
        up.append(mat)
        dimensions.append(mat*dimensions[-1])
    return up, dimensions


def direct(up, n, word):
    size = up[n-1].nrows()
    mat = identity(size)
    rank = n
    for c in reversed(word):
        if c == 'U':
            mat = up[rank]*mat
            rank += 1
        else:
            rank -= 1
            mat = up[rank].transpose()*mat
    require(rank == n, 'unbalanced test input')
    return mat


def identity(size):
    mat = fmpz_mat(size, size)
    for i in range(size):
        mat[i, i] = 1
    return mat


def check(r, n, terms, matrix, dim, colors=None):
    result = critical(r, n, terms, colors)
    # The first entry is a one-row shape of the first colour.
    image = matrix*dim
    d = int(image[0, 0])//int(dim[0, 0])
    require(image == d*dim, 'dimension vector')
    require(d == result['dimension'], 'wrong representation dimension')
    size = matrix.nrows()
    require(size == result['size'], 'rank size')
    M = d*identity(size) - matrix
    S = M.snf()
    diagonal = [abs(int(S[i, i])) for i in range(size)]
    chain = [1]*result['units']
    chain += [a for a, count in result['finite'] for _ in range(count)]
    chain += [0]*result['free']
    require(diagonal == chain, str((r, n, terms, diagonal, chain)))
    for p in (2, 3, 5, 7, 11):
        nullity = modular_nullity(r, result['weights'], result['h'], p)
        require(nullity == sum(s % p == 0 for s in diagonal), 'prime comparison')
    return result


def run():
    total = Counter()
    rng = Random(16437670)
    for r, last in [(1, 6), (2, 4), (3, 3), (4, 3)]:
        up, dims = branch(r, 2*last)
        for n in range(1, last+1):
            tests = []
            for k in range(1, n+1):
                for pos in combinations(range(2*k), k):
                    word = ''.join('U' if i in pos else 'D' for i in range(2*k))
                    mat = direct(up, n, word)
                    ans = check(r, n, [word], mat, dims[n])
                    tests.append((word, mat))
                    total['single'] += 1
                    if r >= 2:
                        require(ans['units'] == dims[n-k].nrows(), 'Agarwal-Gaetz Theorem 5.1')
                    elif k < n:
                        require(ans['units'] >= dims[n-k].nrows(), 'interior lower bound')
                    elif n >= 2 and word == 'U'*(n-1)+'D'*(n-1)+'UD':
                        require(ans['units'] == 0, 'boundary family')
            for _ in range(12):
                terms = []
                mat = fmpz_mat(dims[n].nrows(), dims[n].nrows())
                for _ in range(rng.randint(2, 5)):
                    word, part = rng.choice(tests)
                    weight = rng.randint(1, 7)
                    terms.append(str(weight)+'*'+word)
                    mat += weight*part
                check(r, n, terms, mat, dims[n])
                total['sum'] += 1
            print('Verified r =', r, 'n =', n, 'words =', len(tests), 'sums = 12', flush=True)
        if r == 2:
            terms = ['UUDD', '3*UD', 'DDUU']
            mat = direct(up, 5, terms[0])+3*direct(up, 5, 'UD')+direct(up, 5, terms[2])
            check(r, 5, terms, mat, dims[5])
            total['sum'] += 1
    # Weighted diagrams, with the trivial colour first. Include actual
    # nonabelian groups S3, A4, D8 and a two-colour primitive system.
    for weights, last in [([1,1,2], 3), ([1,1,1,3], 3),
                          ([1,1,1,1,2], 2), ([1,2], 4), ([2,3], 3)]:
        colors = len(weights)
        r = sum(w*w for w in weights)
        up, dims = branch(colors, 2*last, weights)
        for n in range(1, last+1):
            for k in range(1, n+1):
                for pos in combinations(range(2*k), k):
                    word = ''.join('U' if i in pos else 'D' for i in range(2*k))
                    mat = direct(up, n, word)
                    check(r, n, [word], mat, dims[n], colors)
                    total['weighted'] += 1
            terms = ['2*UD', '3*DU', 'DDUU']
            mat = 2*direct(up, n, 'UD')+3*direct(up, n, 'DU')+direct(up, n, 'DDUU')
            check(r, n, terms, mat, dims[n], colors)
            total['weighted'] += 1
        print('Verified weights', weights, 'through rank', last, flush=True)
    # Same r and same number of colours with two different degree lists.
    for weights in [[1]*4 + [2]*7, [1]*8 + [2, 2, 4]]:
        up, dims = branch(11, 2, weights)
        for word in ['UUDD', 'UDUD', 'UD']:
            check(32, 2, [word], direct(up, 2, word), dims[2], 11)
            total['weighted'] += 1
        print('Verified order 32, rank two, weights', weights, flush=True)
    up, dims = branch(3, 4, [1,1,2])
    check(6, 4, ['UUDD'], direct(up, 4, 'UUDD'), dims[4], 3)
    total['weighted'] += 1
    require(critical(1, 6, ['UUUDDD'])['finite'] == [(120, 5), (240, 1), (109440, 1)],
            'the supplied S6 example')
    require(critical(1, 3, ['DDDUUU'])['finite'] == [(2, 1), (912, 1)], 'lower group')
    require(critical(1, 7, ['UDUD'])['units'] == 9, 'AG Example 5.4')
    print('PASS.', total['single'], 'individual words,', total['sum'], 'sums,',
          total['weighted'], 'weighted cases,', sum(total.values()), 'full Smith comparisons,', 5*sum(total.values()), 'modular checks.')


if __name__ == '__main__':
    run()
