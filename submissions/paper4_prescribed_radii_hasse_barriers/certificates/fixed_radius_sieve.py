"""Independent two-prime certificate for the 71/120 four-distance fiber.
Run with adjacent_sieve.py in the same directory for its finite group operations.
"""
from fractions import Fraction
from itertools import product
from adjacent_sieve import Fiber, linear_image

A, B = 71, 120
L, K = A+B, B-A
G = (Fraction(9409,289), Fraction(264251474,4913))
T = (-9359,1328978)
S = (-2401,0)


class Reduction(Fiber):
    def __init__(self,p,radius=(A,B)):
        self.a, self.b = radius
        L, K = self.a+self.b, self.b-self.a
        self.p = p
        self.A, self.B, self.C = L*L+K*K, (L*K)**2, 0
        assert (2*L*K*(L*L-K*K)) % p
        self.sq = {n*n % p: n for n in range(p)}
        self.points = {None}
        for x in range(p):
            rhs = x*(x+L*L)*(x+K*K) % p
            if rhs in self.sq:
                y = self.sq[rhs]
                self.points.update({(x,y), (x,-y % p)})

    def projection(self,t,s):
        L, K = self.a+self.b, self.b-self.a
        if s % self.p == 0:
            return {None}
        u = t*pow(s,-1,self.p) % self.p
        x = L*L*u*u % self.p
        w = self.sq[(1+u*u)*(L*L*u*u+K*K) % self.p]
        y = L*L*u*w % self.p
        ans = {(x,y), (x,-y % self.p)}
        assert ans <= self.points
        return ans

    def joint_images(self):
        A, B = self.a, self.b
        L, K = A+B, B-A
        result = set()
        p = self.p
        for t,s in [(t,1) for t in range(p)] + [(1,0)]:
            f0 = t*t+s*s
            f1 = L*L*t*t + K*K*s*s
            f2 = (A*A+B*B)*f0-4*A*B*t*s
            f3 = (A*A+2*B*B)*f0+2*A*B*(t*t-2*t*s-s*s)
            if all(f0*f % p in self.sq for f in (f1,f2,f3)):
                result.update(product(self.projection(t,s),self.projection(s-t,s+t)))
        return result


if __name__ == '__main__':
    basis = [G,T,S]
    for x,y in basis:
        assert y*y == x*(x+L*L)*(x+K*K)
    nonzero = set(product(range(2), repeat=3)) - {(0,0,0)}
    rows = list(product(range(4),range(4),range(2)))
    remaining = set(product(rows, repeat=2))
    for p in (11,13):
        E = Reduction(p)
        gen = list(map(E.reduce,basis))
        mod2 = E.cosets(2)
        nonzero = {v for v in nonzero if linear_image(E,gen,v,mod2) == mod2[None]}
        mod4 = E.cosets(4)
        joint = {(mod4[P],mod4[Q]) for P,Q in E.joint_images()}
        image = {r:linear_image(E,gen,r,mod4) for r in rows}
        remaining = {(r,s) for r,s in remaining if (image[r],image[s]) in joint}
        print(p,'local elliptic points',len(E.points),'unresolved mod-2 kernel vectors',len(nonzero),
              'remaining global mod-4 pairs',len(remaining))
    assert not nonzero and not remaining
