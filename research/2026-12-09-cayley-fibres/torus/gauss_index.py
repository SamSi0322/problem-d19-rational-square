"""Exact identities for the dyadic Gauss-place index-four proof."""
import sympy as s

z,t,u,h,x = s.symbols("z t u h x")
H = (z**2*t**4-z**2*t**2+1)*(z**2*u**4-z**2*u**2+1) - (4-z**2)*z**2*t**2*u**2
G = (z*t*t+z*t+1)*(z*u*u+z*u+1)-z**2*t*u
D = s.Poly(s.expand((H-G**2)/2),z,t,u,domain=s.ZZ)
d = s.Poly(D.as_expr(),z,t,u,modulus=2).as_expr()

def zero_mod_two(expr,*variables):
    numerator = s.fraction(s.cancel(expr))[0]
    return s.Poly(numerator,*variables,modulus=2).is_zero

assert zero_mod_two(G-((z*t*u+1)**2+(z*t*u+1)*z*(t+u)+z*(t+u)**2),z,t,u)
assert zero_mod_two(d.subs({z:1/t**2,u:t})-1/t**4,t)
N = ((h*h+h)*x**8 + x**7 + (h*h+h)*x**5+x**4+
     (h**4+h**2)*x**3 + (h**6+h**5+h**4+h**3)*x+
     h**10+h**9+h**6+h**5)
# The projective graph is [U0:U1]=[h(X+(h+1)W):X+hW].
value = d.subs(z,1/(h*h+h)).subs({t:x,u:h*(x+h+1)/(x+h)})
assert zero_mod_two(value*(x+h)**4*h**2*(h+1)**4-N,h,x)

# Reduce coefficient polynomials modulo h²+h+1 in characteristic two.
quad = h*h+h+1
def rem4(expr):
    return s.Poly(expr,h,modulus=2).rem(s.Poly(quad,h,modulus=2)).as_expr()
factors = [x*x+x+h,x*x+x+h+1,x*x+h*x+h,x*x+(h+1)*x+h+1]
delta = s.Poly(s.expand(N-s.prod(factors)),x)
assert all(rem4(coefficient)==0 for coefficient in delta.all_coeffs())
for q in factors:
    assert all(rem4(q.subs(x,c))!=0 for c in [0,1,h,h+1])
print("H-G^2 divisible by 2; G special-fibre factorization verified.")
print("D at the intersection is z^2. Component restriction is the stated octic.")
print("At h^2+h+1=0 the octic is a product of four irreducible quadratics.")
