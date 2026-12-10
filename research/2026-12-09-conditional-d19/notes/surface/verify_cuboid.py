"""Exact polynomial checks for the cuboid transfer. No conjecture is tested."""
import sympy as sy

x, y = sy.symbols('x y')
u, v = x + y - 1, y - x
s = (1 + u**2 + v**2) / 2
w = 1 - s
r_a, r_b = x**2 + y**2, (x - 1)**2 + y**2
r_c, r_d = (x - 1)**2 + (y - 1)**2, x**2 + (y - 1)**2
checks = [s+u-r_a, s+v-r_b, s-u-r_c, s-v-r_d, s**2-u**2-v**2-w**2,
          v**2+w**2-r_a*r_c, u**2+w**2-r_b*r_d,
          (s-w)*(s+w)-u**2-v**2, s+w-1,
          (1+u-v)/2-x, (1+u+v)/2-y]
z = sy.symbols('z')
checks.append(((z+1)**2+1)*((z-1)**2+1)-(z**4+4))
assert all(sy.expand(poly) == 0 for poly in checks)
print(f'{len(checks)} exact polynomial identities verified')
