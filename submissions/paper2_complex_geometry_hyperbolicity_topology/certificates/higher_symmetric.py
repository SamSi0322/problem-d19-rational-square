"""Pole obstruction for arbitrary symmetric degree on the original D19 surface.

Generalizes the v22.0.2 Paper 2 check_sym.py expansion to arbitrary order.
Finite field ranks give lower bounds for the characteristic-zero ranks.
"""

import argparse
from functools import cache
from itertools import product
from math import comb


def obstruction_degree(degree, prime):
    imaginary = next(i for i in range(prime) if i * i % prime == prime - 1)
    length = (degree + 1) // 2

    def multiply(f, g):
        return tuple(sum(f[k] * g[j - k] for k in range(j + 1)) % prime for j in range(length))

    @cache
    def binomial_series(twice_power, ratio):
        coeff = [1]
        for j in range(1, length):
            coeff.append(coeff[-1] * (twice_power - 2 * (j - 1)) * ratio * pow(2 * j, -1, prime) % prime)
        return tuple(coeff)

    def indices(weight, char):
        h = [(weight + e) // 2 for e in char]
        return range((2 * sum(h) - 3 * weight - sum(char)) // 2 + 1)

    @cache
    def expansion(weight, char, monomial, corner, conjugate):
        im = -imaginary if conjugate else imaginary
        sites = (0, 1, im, 1 + im)
        h = [(weight + e) // 2 for e in char]
        if corner == 4:
            order = 2 * sum(h) - 3 * weight - sum(char) - 2 * monomial
            leading = pow(-2, weight, prime)
            series = (1,) + (0,) * (length - 1)
            for j in range(4):
                series = multiply(series, binomial_series(char[j] - 2 * h[j], -sites[j]))
        else:
            order = weight + char[corner] - 2 * h[corner]
            leading = pow(2, weight, prime)
            series = tuple(comb(monomial, k) * pow(sites[corner], monomial-k, prime) % prime if k <= monomial else 0 for k in range(length))
            for j in range(4):
                if j != corner:
                    diff = (sites[corner] - sites[j]) % prime
                    leading = leading * pow(diff, -h[j], prime) % prime
                    series = multiply(series, binomial_series(char[j] - 2 * h[j], pow(diff, -1, prime)))
        return tuple((order + 2*j, c * leading % prime) for j, c in enumerate(series) if c and order + 2*j < degree)

    total_cols = total_rank = 0
    deficient = []
    for char in product((0, 1), repeat=4):
        columns = [(a, i, j) for a in range(degree + 1) for i in indices(a, char) for j in indices(degree - a, char)]
        if not columns:
            continue
        rows = {}
        for col, (a, i, j) in enumerate(columns):
            b = degree - a
            for corner in range(5):
                for r, f in expansion(a, char, i, corner, False):
                    for t, g in expansion(b, char, j, corner, True):
                        for k in range(min(b, (degree - r - t - 1) // 2) + 1):
                            power = r + t + 2*k - degree
                            assert power < 0 and power % 2 == 0
                            row = rows.setdefault((corner, k, power, t+b-k), {})
                            row[col] = (row.get(col, 0) + f*g*comb(b,k)) % prime

        pivots = {}
        for row in sorted(rows.values(), key=len):
            row = {j: c for j, c in row.items() if c}
            while row:
                j = min(row)
                if j not in pivots:
                    inv = pow(row[j], -1, prime)
                    pivots[j] = {t: c * inv % prime for t, c in row.items()}
                    break
                multiplier = row[j]
                for t, c in pivots[j].items():
                    v = (row.get(t, 0) - multiplier*c) % prime
                    if v:
                        row[t] = v
                    else:
                        row.pop(t, None)
            if len(pivots) == len(columns):
                break
        total_cols += len(columns)
        total_rank += len(pivots)
        if len(columns) != len(pivots):
            deficient.append((''.join(map(str,char)),len(columns)-len(pivots)))
    return total_cols, total_rank, deficient


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--first', type=int, default=2)
    parser.add_argument('--last', type=int, default=12)
    parser.add_argument('--prime', type=int, default=257)
    args = parser.parse_args()
    for m in range(args.first,args.last+1):
        n, r, deficient = obstruction_degree(m, args.prime)
        print(f'p={args.prime} m={m} ambient={n} rank={r} nullities={deficient}', flush=True)
