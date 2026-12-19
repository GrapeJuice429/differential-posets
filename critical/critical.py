#!/usr/bin/env python3
"""Exact critical groups for balanced words and their sums in finite group towers.

Python 3.10+, no external packages. Input words act from right to left.
Examples
    python3 critical.py 1 6 UUUDDD
    python3 critical.py 1 2 UDUD --prime 2
    python3 critical.py 2 5 UUDD '3*UD' DDUU --blocks
    python3 critical.py 6 4 UUDD --colors 3
A factor d with multiplicity m means m copies of the cyclic group of order d.
"""

import argparse
from collections import Counter, defaultdict
from math import gcd
import re


def require(condition, message):
    if not condition:
        raise ValueError(message)


def ranks(r, n):
    """Euler's recurrence for the r-coloured partitions through rank n."""
    require(r >= 1 and n >= 1, 'r and n must be positive')
    sigma = [0] * (n+1)
    for d in range(1, n+1):
        for k in range(d, n+1, d):
            sigma[k] += d
    p = [1]
    for k in range(1, n+1):
        value, rem = divmod(r * sum(sigma[i]*p[k-i] for i in range(1, k+1)), k)
        require(rem == 0, 'partition recurrence')
        p.append(value)
    return p


# Polynomial coefficients are stored in order of increasing degree.
def extend(poly, root):
    """Multiply by x - root."""
    return [a - root*b for a, b in zip([0]+poly, poly+[0])]


def from_roots(roots):
    poly = [1]
    for root in roots:
        poly = extend(poly, root)
    return poly


def evaluate(poly, t):
    v = 0
    for b in reversed(poly):
        v = v*t + b
    return v


def remove_linear(poly, root):
    q = []
    a = 0
    for c in reversed(poly):
        a = a*root + c
        q.append(a)
    require(q[-1] == 0, 'linear factor is missing')
    return list(reversed(q[:-1]))


def polynomial(r, n, words):
    """Read a list of words, with optional positive prefactors such as 3*UD."""
    result = [0]
    for term in words:
        match = re.fullmatch(r'(?:(\d+)\*)?([UD]+)', term.upper())
        require(match, 'expected UD letters with an optional prefactor, e.g. 3*UUDD')
        mult = int(match[1] or 1)
        require(mult > 0, 'multiplicities must be positive')
        step = 0
        poly = [1]
        for c in reversed(match[2]):
            if c == 'U':
                step += 1
            else:
                poly = extend(poly, -r*step)
                step -= 1
                require(n + step >= 0, 'the word descends below rank zero')
        require(step == 0, 'the word must have equally many U and D')
        result.extend([0] * max(0, len(poly)-len(result)))
        for i, x in enumerate(poly):
            result[i] += mult*x
    require(len(result) > 1, 'supply at least one nonempty word')
    return result


def remainder(poly, monic):
    """Remainder under division by a monic polynomial."""
    require(monic[-1] == 1, 'need a monic modulus')
    a = poly[:]
    d = len(monic)-1
    for top in range(len(a)-1, d-1, -1):
        k = a[top]
        for j in range(d+1):
            a[top-d+j] -= k * monic[j]
    return (a+[0]*d)[:d]


def presentation(monic, poly):
    """Integer matrix of multiplication, using the smaller monic modulus."""
    if poly[-1] == 1 and len(poly) < len(monic):
        monic, poly = poly, monic
    row = remainder(poly, monic)
    matrix = []
    for _ in range(len(row)):
        matrix.append(row)
        row = remainder([0]+row, monic)
    return matrix  # transpose of the usual column convention, with identical Smith form


def smith_units_removed(matrix):
    """Nonunit diagonal entries by integer row and column operations."""
    a = [row.copy() for row in matrix]
    n = len(a)
    diagonal = []
    for i in range(n):
        while True:
            pivots = ((abs(a[u][v]), u, v) for u in range(i, n)
                      for v in range(i, n) if a[u][v])
            pivot = min(pivots, default=None)
            require(pivot is not None, 'unexpected singular block')
            _, u, v = pivot
            a[i], a[u] = a[u], a[i]
            for row in a:
                row[i], row[v] = row[v], row[i]
            if a[i][i] < 0:
                a[i] = [-x for x in a[i]]
            d = a[i][i]
            for u in range(i+1, n):
                q = a[u][i] // d
                if q:
                    a[u] = [x-q*y for x, y in zip(a[u], a[i])]
            for v in range(i+1, n):
                q = a[i][v] // d
                if q:
                    for row in a:
                        row[v] -= q*row[i]
            if any(a[i][j] or a[j][i] for j in range(i+1, n)):
                continue
            bad = next((u for u in range(i+1, n)
                        if any(x % d for x in a[u][i+1:])), None)
            if bad is None:
                if d > 1:
                    diagonal.append(d)
                break
            a[i] = [x+y for x, y in zip(a[i], a[bad])]
    require(all(v % u == 0 for u, v in zip(diagonal, diagonal[1:])), 'Smith order')
    return diagonal


def normalize(factors):
    """Combine block factors, keeping equal orders compressed. No prime factoring."""
    counts = Counter(factors)
    while True:
        ds = sorted(counts)
        bad = next(((u, v) for u, v in zip(ds, ds[1:]) if v % u), None)
        if bad is None:
            return [(d, counts[d]) for d in ds]
        u, v = bad
        k = min(counts[u], counts[v])
        for d in (u, v):
            counts[d] -= k
            if counts[d] == 0:
                del counts[d]
        g = gcd(u, v)
        if g > 1:
            counts[g] += k
        counts[(u//g)*v] += k


def critical(r, n, words, colors=None):
    """Return dimension, invariant factors with multiplicities, and block details."""
    if colors is None:
        colors = r
    require(1 <= colors <= r, 'colors must lie between 1 and r')
    # A nonabelian base has fewer irreducibles than its order. The caller
    # supplies actual tower parameters. We do not test group existence.
    p = ranks(colors, n)
    weights = [p[i] - (p[i-1] if i else 0) for i in range(n, -1, -1)]
    F = polynomial(r, n, words)
    d = evaluate(F, r*n)
    h = F.copy()
    h[0] -= d
    require(all(evaluate(h, r*j) < 0 for j in range(n)), 'top value is not simple')
    factors = Counter()
    blocks = []
    last = 0
    for end in sorted(set(weights)-{0}):
        # These layers have the same set of roots. The first one contains rn.
        roots = [r*j for j, weight in enumerate(weights) if weight >= end]
        P = from_roots(roots)
        H = h
        if last == 0:
            require(end == 1 and roots[-1] == r*n, 'unique top root')
            P, H = remove_linear(P, r*n), remove_linear(H, r*n)
        matrix = presentation(P, H)
        smith = smith_units_removed(matrix)
        for x in smith:
            factors[x] += end-last
        blocks.append((last+1, end, len(matrix), smith))
        last = end
    chain = normalize(factors)
    units = p[n] - 1 - sum(k for _, k in chain)
    require(units >= 0, 'too many generators')
    return dict(dimension=d, size=p[n], units=units, free=1, finite=chain,
                weights=weights, h=h, blocks=blocks)


def modular_nullity(r, weights, h, prime):
    """Root-count formula for a prime supplied by the caller, independent of Smith."""
    require(prime >= 2, 'use a prime modulus')
    classes = defaultdict(list)
    for j, weight in enumerate(weights):
        if weight:
            classes[(r*j) % prime].append(weight)
    answer = 0
    for u, values in classes.items():
        coeffs = [0]
        for c in reversed(h):
            coeffs = [(a+u*b) % prime for a, b in zip([0]+coeffs, coeffs+[0])]
            coeffs[0] = (coeffs[0]+c) % prime
        e = next((i for i, c in enumerate(coeffs) if c), len(values))
        answer += sum(sorted(values, reverse=True)[:e])
    return answer


def decimal(value):
    """Format computed integers without changing the interpreter's global digit limit."""
    try:
        return str(value)
    except ValueError:
        digits = []
        remaining = abs(value)
        while remaining:
            remaining, part = divmod(remaining, 10**100)
            digits.append(part)
        sign = '-' if value < 0 else ''
        return sign + str(digits.pop()) + ''.join(f'{x:0100d}' for x in reversed(digits))


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('r', type=int, help='order of the base group H')
    parser.add_argument('n', type=int, help='rank')
    parser.add_argument('words', nargs='+', help='balanced words with optional multiplicities')
    parser.add_argument('--colors', type=int,
                        help='number of irreducibles of H (default r for abelian H)')
    parser.add_argument('--prime', type=int, help='also check this prime (primality is assumed)')
    parser.add_argument('--blocks', action='store_true', help='print the small presentation data')
    args = parser.parse_args()
    try:
        result = critical(args.r, args.n, args.words, args.colors)
        print('Representation dimension =', decimal(result['dimension']))
        print('Full matrix size =', decimal(result['size']))
        print('Unit entries =', decimal(result['units']))
        print('Free rank of the full cokernel =', decimal(result['free']))
        print('Critical group =', ' + '.join('C_'+decimal(d) + ('^'+decimal(k) if k>1 else '')
                                             for d, k in result['finite']) or 'trivial')
        if args.blocks:
            for first, last, size, factors in result['blocks']:
                detail = '[' + ', '.join(map(decimal, factors)) + ']'
                print('Layers', decimal(first), 'to', decimal(last), 'size', size,
                      'nonunit entries', detail)
        if args.prime is not None:
            q = args.prime
            nullity = modular_nullity(args.r, result['weights'], result['h'], q)
            require(nullity == 1+sum(k for d, k in result['finite'] if d % q == 0),
                    'inconsistent nullity, verify primality')
            print('Critical group rank modulo', q, '=', decimal(nullity-1))
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == '__main__':
    main()
