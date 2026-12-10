"""Check the symbolic torus identities and an independent marked pair exactly."""
from fractions import Fraction
from sympy import Symbol, cancel, expand, sqrt

x = Symbol("x")
prev, cur = 2, x
for power in range(1, 32):
    if power % 2:
        assert expand(cur).coeff(x, 1) == (-1)**(power//2)*power
        assert expand(cur).subs(x, 0) == 0
    prev, cur = cur, expand(x*cur-prev)
print("Odd Chebyshev trace coefficients independently checked through 31.")

def v2(q):
    q = Fraction(q)
    assert q
    return (q.numerator & -q.numerator).bit_length() - (q.denominator & -q.denominator).bit_length()

n = 161
depths = []
for a in (Fraction(8, 25), Fraction(80, 233)):
    # Normalizing by the hypotenuse makes the torus trace independent of its scale.
    even = 2*a/(1+a*a)
    odd = (1-a*a)/(1+a*a)
    assert even**2+odd**2 == 1
    d = a**4-6*a*a+1
    assert sqrt(d/n).is_Rational
    trace = 2*even**2/odd**2
    assert v2(trace) == 1+2*v2(even)
    depths.append(v2(trace))
assert depths == [9, 11]
print("At n=161 the selected two quadratic torus traces have depths 9 and 11.")

r, d = Symbol("r"), Symbol("d")
L = (r+d)/(r-d)
assert cancel(L + 1/L - 2*(r**2+d**2)/(r**2-d**2)) == 0
assert cancel(L - (r+d)**2/(r**2-d**2)) == 0
print("Norm-one element, trace, and squareclass identities verified.")
