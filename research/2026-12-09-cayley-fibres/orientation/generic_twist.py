"""Exact arithmetic for the generic congruent-number twist on the local family."""
import sympy as S
r, x, u = S.symbols("r x u")
F = r**8-20*r**6-26*r**4-20*r**2+1
forms = [x**4-20*x**3-26*x**2-20*x+1,
         x**4-24*x**2+16,
         x**4-16*x**2-64]
quotient_x = [r**2, r+1/r, r-1/r]
y_denom = [1,r**2,r**2]
for form, X, den in zip(forms,quotient_x,y_denom):
    assert S.factor(form.subs(x,X)-F/den**2) == 0
difs=[S.expand(S.diff(X,r)*den) for X,den in zip(quotient_x,y_denom)]
assert difs == [2*r,r**2-1,r**2+1]
assert S.Matrix([[p.coeff(r,i) for i in range(3)] for p in difs]).det()!=0
print("Quotient differential factors:",difs)
def quartic_invariants(f):
    e,d,c,b,a=S.Poly(f,x).all_coeffs()[::-1]
    I=12*a*e-3*b*d+c*c
    J=72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3
    return I,J,S.cancel(1728*4*I**3/(4*I**3-J**2))
def quartic_points(f,p):
    # All three leading coefficients are one. Two points lie over infinity.
    return 2+sum(int((y*y-int(f.subs(x,t)))%p==0) for t in range(p) for y in range(p))
assert S.gcd(F,F.diff(r))==1
for f in forms:
    I,J,j=quartic_invariants(f)
    disc=S.discriminant(f,x)
    N=quartic_points(f,3)
    assert disc%3
    print("f =", f, "; (I,J,j) =", (I,J,j), "; disc =", disc, "; #F3 =",N,"; trace =",4-N)
assert [quartic_invariants(f)[2] for f in forms]==[128,1728,128]
assert [quartic_points(f,3) for f in forms]==[6,4,2]
assert 1+sum((y*y-(x0**3-x0))%3==0 for x0 in range(3) for y in range(3))==4
d=x**4-6*x*x+1
assert S.expand(forms[1]-16*d.subs(x,x/2))==0
I,J,_=quartic_invariants(d)
assert 27*I==6**4 and 27*J==0
m,l=r*r+1,2*r
h,k,rho=2*l*m,m**2-l**2,m**2+l**2
assert S.expand(k*k-h*h-F)==0
assert S.expand(h*h+k*k-rho*rho)==0
X,Y=rho**2,2*rho*h*k
assert S.expand(Y**2-X*(X-F)*(X+F))==0
assert S.factor(S.diff(X/F,r))!=0
print("The mark satisfies Y^2=X(X-F)(X+F), and X/F is nonconstant.")
