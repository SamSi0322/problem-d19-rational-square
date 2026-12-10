"""Verify the canonical-kernel norm identities and four residue specializations."""
from sympy import I, conjugate, expand, simplify, symbols, sympify, together

x, y, side = symbols("x y side", real=True)
vertices = tuple(map(sympify, (0, 1, 1 + I, I)))
ua, ub, uc, ud = [x + I*y - side*c for c in vertices]
t = I*ua/uc
assert simplify(together(t**3 - t - (1-I)**2*ua*ub*ud/uc**3)) == 0
assert simplify(together((t-I)*(conjugate(t)+I)*uc*conjugate(uc) - 2*side**2)) == 0
assert simplify(together((1+I)*t/(t-I) - (x+I*y)/side)) == 0
assert expand((I*ua*conjugate(uc)).as_real_imag()[1] - x*x - y*y + side*(x+y)) == 0
for j, c in enumerate(vertices):
    values = {x: side*c.as_real_imag()[0] if c else 0,
              y: side*c.as_real_imag()[1] if c else 0}
    a, b = simplify((I*ua).subs(values)), simplify(uc.subs(values))
    residue = (0, -1, None, 1)[j]
    assert (b == 0 and a != 0) if residue is None else (b != 0 and simplify(a-residue*b) == 0)
print("Verified norm, elliptic, plane recovery and determinant identities.")
print("Four projective kernel residues, in A,B,C,D order: 0, -1, infinity, 1.")
