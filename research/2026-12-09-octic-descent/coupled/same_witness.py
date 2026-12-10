"""Exact symbolic and finite checks for the simultaneous local witness theorem."""
from math import gcd
from sympy import I, cancel, expand, factorint, legendre_symbol, sqrt_mod, symbols


def bit(a, p):
    symbol = int(legendre_symbol(a, p))
    assert symbol != 0
    return (1 - symbol) // 2


def verify_formulas():
    s, t = symbols("s t")
    a = s**2 - 2*s - 1
    b = s**2 + 2*s - 1
    assert expand(I*b**2-a*b - (I-1)*b*(s-I)**2) == 0
    # At the three rational roots, normalized x-classes follow by Kummer.
    # Taking squareclass products, these four quotients must literally be squares.
    m_a, m_c = symbols("m_a m_c", nonzero=True)
    t0, t_minus_one = I/(m_a*m_c), (I-1)/m_c
    t_plus_one = t0*t_minus_one/(m_a*m_c)
    offset = (I-1)/m_c
    classes = [
        (1+I)*t0/(offset*m_a),
        I*t_plus_one/offset,
        (I-1)/(offset*m_c),
        t_minus_one/offset,
    ]
    roots = [1/m_a, I/(m_a*m_c), 1, 1]
    for square, root in zip(classes, roots):
        assert cancel(square-root**2) == 0
    z = (1+I)*t/(t-I)
    for corner, numerator in [(0,(1+I)*t), (1,I*(t+1)), (1+I,I-1), (I,t-1)]:
        assert cancel((z-corner)*(t-I)-numerator) == 0


def check_ramified_rows(bound):
    total_rows = 0
    nonzero_rows = 0
    seeds_with_square_factors = 0
    for r in range(1, bound+1):
        for s in range(1,r):
            if gcd(r,s)!=1 or (r-s)%2 == 0:
                continue
            a, b = abs(r*r-s*s+2*r*s), abs(r*r-s*s-2*r*s)
            assert gcd(a,b)==1
            fa, fb = factorint(a), factorint(b)
            seeds_with_square_factors += int(any(e>1 for e in (*fa.values(),*fb.values())))
            omega = {p for p,e in fa.items() if e%2}
            support = omega | {p for p,e in fb.items() if e%2}
            for p in sorted(support):
                assert p%8 in (1,7)
                if p%8 != 1:
                    continue
                i = int(sqrt_mod(-1, p))
                target = bit(1+i,p)
                assert target == bit(1-i,p)
                row = sum(bit(q,p)*(int(q in omega)^int(p in omega))
                          for q in support if q!=p) % 2
                assert row==target==bit(b if p in omega else a,p)
                total_rows += 1
                nonzero_rows += target
    assert seeds_with_square_factors>0 and 0<nonzero_rows<total_rows
    return total_rows,nonzero_rows,seeds_with_square_factors


if __name__ == "__main__":
    verify_formulas()
    print("Gaussian Kummer and all four reconstruction identities verified.")
    rows, odd, imprimitive = check_ramified_rows(80)
    print(f"Primitive Euclid parameters 1<=s<r<=80: {rows} split ramified rows, "
          f"{odd} with nonsquare 1+i, {imprimitive} seed pairs with square factors.")
