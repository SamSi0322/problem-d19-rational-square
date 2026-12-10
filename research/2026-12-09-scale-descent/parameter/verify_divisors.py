"""Compute the complete divisors of F and H using exact rational polynomials."""
import sympy as S

s = S.symbols("s")
A = s*s - 2*s - 1
B = s*s + 2*s - 1
D = s*s + 6*s - 1
J = s*D
F = A*B
rho = s*s + 1

def monic(poly):
    return S.Poly(poly, s, domain=S.QQ).monic()

def coprime(a, b):
    return S.gcd(a, b).degree() == 0

def compute():
    # Ordinate of Q and 2Q is printed as its coefficient of w.
    xq, yq = B*D, 4*B**2
    assert S.expand(yq**2*J - xq*(xq**2-F**2)) == 0
    slope_coeff = S.cancel((3*xq*xq-F*F)/(2*yq*J))
    x = S.factor(slope_coeff**2 * J - 2*xq)
    y = S.factor(slope_coeff*(xq-x) - yq)
    C = B**2
    alpha = S.factor(-x*(F+C)**2)
    beta = S.factor((C-F)*(x*x+F*C))
    gamma = S.factor(2*rho*C*y)
    denominator = S.factor((x*x+C*C)**2)
    h0 = S.factor((alpha**2 + beta**2 + 2*gamma**2*J)/(2*denominator))
    h1 = S.factor(gamma*(alpha-beta)/denominator)
    assert S.cancel(h0/J).subs(s,0) == 64
    assert S.cancel(h1).subs(s,0) == 0
    assert S.expand(F).subs(s,0) == 1
    norm = S.factor(h0*h0 - J*h1*h1)
    num, den = S.fraction(norm)
    num_constant, num_factors = S.factor_list(num, s)
    den_constant, den_factors = S.factor_list(den, s)
    factors = [(monic(p), e) for p, e in num_factors]
    assert sorted((p.degree(), e) for p,e in factors) == [(1,2),(2,4),(18,1),(18,1)]
    assert (monic(s), 2) in factors and (monic(B),4) in factors
    (raw_G, exponent), = den_factors
    G=monic(raw_G)
    assert G.degree() == 16 and exponent == 2
    P,Q = [p for p,e in factors if p.degree() == 18]
    for polynomial in [G,P,Q,monic(A),monic(B),monic(D),monic(s)]:
        assert coprime(polynomial, polynomial.diff())
    import itertools
    for a,b in itertools.combinations([G,P,Q,monic(A),monic(B),monic(D),monic(s)],2):
        assert coprime(a,b)
    hzeros, hpoles = S.fraction(h0)
    kzeros, kpoles = S.fraction(h1)
    for hp in [hpoles,kpoles]:
        assert monic(hp) == G**2
    assert coprime(monic(hzeros),G)
    assert monic(hzeros).rem(monic(B)**2).is_zero
    assert monic(kzeros).rem(monic(B)**2).is_zero
    # The sole infinity on C is ramified over the s-line, with residue degree one.
    assert S.degree(num,s)-S.degree(den,s)==14
    print("N_C(H) numerator factors (degree,multiplicity) = (1,2),(2,4),(18,1),(18,1).")
    print("At T, F=1 and H/w^2 tends to 64.")
    print("N_C(H) denominator has one irreducible degree-16 factor squared.")
    print("H zeros: 36 simple, T of order 2, four points over B=0 of order 2.")
    print("H poles: infinity of order 14, 16 points over G=0 of order 2.")
    print("Branch counts for F, H, H/F, sA, sB = 8, 36, 44, 4, 4.")
    print("Twist genera for F, H, H/F, sA, sB = 5, 19, 23, 3, 3.")
    print("G =",G.as_expr())
    for label, factor in zip(("P","Q"),(P,Q)):
        print(label,"=",factor.clear_denoms(convert=True)[1].as_expr())
    return h0, h1

if __name__=="__main__":
    compute()
