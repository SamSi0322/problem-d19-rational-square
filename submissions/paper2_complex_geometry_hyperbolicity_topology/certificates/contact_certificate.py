"""Verify nonvanishing of two mixed contact determinants at one regular fibre.

Input: v22.0.2 `quartics_integer.txt` and `sections_integer.txt`.
The coefficients use the common weight-m multiplier H_m=H_2^(m/2).
"""

from argparse import ArgumentParser
from itertools import permutations
from pathlib import Path

import sympy as sp


def read_blocks(path):
    blocks = []
    for line in path.read_text().splitlines():
        if line.strip() == 'section':
            blocks.append([])
        elif line.strip():
            blocks[-1].append(tuple(map(int, line.split())))
    return blocks


def factor_jet(x, exponent, q_power):
    q = x * (4*x*x-1)
    dq = 12*x*x-1
    base = x**exponent * q**q_power
    dx = (exponent*x**(exponent-1)*q**q_power if exponent else 0)
    dx += (q_power*x**exponent*q**(q_power-1)*dq if q_power else 0)
    return base, dx


def values(weight, block, x, y):
    result = [[0]*(weight+1) for _ in range(3)]
    for j, l, h, coeff in block:
        a = (j+1)//2
        b = (weight-j+1)//2
        # Common constant 4^(weight/2+1) times the cleared section.
        scale = 4**(weight//2+1-a-b) * coeff
        X, Xp = factor_jet(x, l, a)
        Y, Yp = factor_jet(y, h, b)
        for out, val in zip(result, (X*Y, Xp*Y, X*Yp)):
            out[j] += scale * val
    return result


def quadratic(x, y):
    u, v = sp.symbols('u v')
    a = u*u-sp.Rational(1,4)
    b = v*v-sp.Rational(1,4)
    radial = u*u+v*v
    p1 = radial**3+4*u*u*v*v+radial/4

    def trans(s, t):
        return (s*s+t*t)**3 - 3*s**4/2 + 3*s*s*t*t-3*s*s/4+t**4/2+t*t/4-sp.Rational(1,8)

    forms = (2*u*v*trans(u,v)*b, -4*p1*a*b, 2*u*v*trans(v,u)*a)
    # H_2 omega_2, times a global integer constant for the finite-field test.
    polys = [128*u*v*f for f in forms]
    return [[int(sp.diff(f,z).subs({u:x,v:y}) if z is not None else f.subs({u:x,v:y})) for f in polys] for z in (None, u, v)]


def main():
    parser = ArgumentParser()
    parser.add_argument('coefficients', type=Path, nargs='?', default=Path(__file__).parent)
    args = parser.parse_args()
    p = 1009
    t = sp.Symbol('t')
    quartics = read_blocks(args.coefficients/'quartics_integer.txt')
    sextics = read_blocks(args.coefficients/'sections_integer.txt')
    for weight, block in [(4,quartics[0])]+[(6,b) for b in sextics]:
        data = {(j,l,k): c for j,l,k,c in block}
        assert all(data.get((weight-j,k,l))==c for (j,l,k),c in data.items())
        assert all((l+k+(j+1)//2+(weight-j+1)//2)%2==0 for j,l,k in data)
    print('Coefficient symmetries: variable swap and simultaneous negation verified.')
    x, y = 1, 2

    def poly(coefficients):
        return sp.Poly.from_list(list(reversed(coefficients)),t,modulus=p)

    def row(weight, jets):
        v, dx, dy = map(poly,jets)
        t_poly = poly([0,1])
        return (weight*v - t_poly*v.diff(), v.diff(), dx+t_poly*dy)

    def det(rows):
        ans = poly([0])
        for a,b,c in permutations(range(3)):
            sign = (-1)**((a>b)+(a>c)+(b>c))
            ans += sign*rows[0][a]*rows[1][b]*rows[2][c]
        return ans

    row2 = row(2,quadratic(x,y))
    row4 = row(4,values(4,quartics[0],x,y))
    minors = [det([row2,row4,row(6,values(6,block,x,y))]) for block in sextics]
    for j in range(7):
        for k in range(j+1,7):
            a,b = minors[j],minors[k]
            if a.gcd(b).degree()==0 and max(a.degree(),b.degree())==11:
                print(f'p={p}, (u,v)=({x},{y}), quartic index 1, sextic indices {j+1},{k+1}.')
                print('binary minors, descending t coefficients:',[int(v)%p for v in a.all_coeffs()],[int(v)%p for v in b.all_coeffs()])
                print(f'degrees = {a.degree()},{b.degree()}, affine gcd = 1')
                print(f'ordinary univariate resultant modulo {p} = {int(a.resultant(b))%p}')
                return
    raise AssertionError('No pair passed the projective resultant test')


if __name__=='__main__':
    main()
