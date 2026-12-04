"""Exact certificate of the adjacent pair-sum bound N >= 225. Python >= 3.8."""
from fractions import Fraction as F
from itertools import product


def primes(n):
    found = []
    for x in range(2, n + 1):
        if all(x % p for p in found if p * p <= x):
            found.append(x)
    return found


def strip(n, p):
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v, n


def initial_test(n):
    # v22.0.2 Paper 1, Prop. 6.3, plus the inert-prime and 2-adic lemmas.
    if n % 8 not in (0, 1, 4, 7) or n % 11 in (2, 9):
        return False
    h = n * n - 1
    if n % 3:
        v, h3 = strip(h, 3)
        if not v or v % 2 or h3 % 3 != 2:
            return False
    if n % 2:
        v, h2 = strip(h, 2)
        if v % 2 or h2 % 8 != 7:
            return False
    # Factor N-1 and N+1 independently. All their primes are <= N+1.
    for p in primes(n + 1):
        if p % 8 in (3, 5) and strip(h, p)[0] % 2:
            return False
    return True


CASES = {
    48: (2, [(0, 195519614976)]),
    72: (6, [(0, 2228165231616), (F(-30424064, 9), F(62045458666496, 27))]),
    120: (6, [(230400, 47755837670400),
              (F(17481447346176, 15625), F(49423258750385304576, 1953125))]),
    168: (2, [(0, 359703693812736), (F(278697853682728270868480, 85028556114649),
                                      F(25887977362622793378262311119598592, 784056223588897091357))]),
    192: (6, [(0, 801500490694656)]),
}


class Fiber:
    def __init__(self, n, p):
        self.n, self.p = n, p
        self.h = h = n*n - 1
        self.k, self.l, self.m = k, l, m = 4*h, (n*n-5)*h, -16*n*n*h*h
        self.A, self.B, self.C = k*k - 4*l, 2*k*m + 4*m, m*m
        A, B, C = self.A, self.B, self.C
        disc = A*A*B*B - 4*B**3 - 4*A**3*C - 27*C*C + 18*A*B*C
        assert p > 2 and disc % p and (n*h) % p
        self.sq = {y*y % p: y for y in range(p)}
        self.points = {None}
        for x in range(p):
            rhs = (x**3 + A*x*x + B*x + C) % p
            if rhs in self.sq:
                y = self.sq[rhs]
                self.points.update({(x, y), (x, -y % p)})

    def add(self, P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        p = self.p
        x,y = P
        z,w = Q
        if x == z and (y+w) % p == 0:
            return None
        if x == z:
            slope = (3*x*x+2*self.A*x+self.B)*pow(2*y, -1, p) % p
        else:
            slope = (w-y)*pow(z-x, -1, p) % p
        a = (slope*slope-self.A-x-z) % p
        return a, (slope*(x-a)-y) % p

    def multiple(self, P, m):
        R = None
        for _ in range(m):
            R = self.add(R, P)
        return R

    def reduce(self, P):
        u, v = map(F, P)
        if u.denominator % self.p == 0:
            return None
        return tuple(s.numerator*pow(s.denominator, -1, self.p) % self.p for s in (u,v))

    def cosets(self, m):
        subgroup = {self.multiple(P, m) for P in self.points}
        quotient = {}
        for P in self.points:
            if P not in quotient:
                for Q in subgroup:
                    quotient[self.add(P,Q)] = P
        assert quotient.keys() == self.points
        return quotient

    def allowed(self):
        n,p,h = self.n,self.p,self.h
        allowed = set()
        for a,b in [(a,1) for a in range(p)] + [(1,0)]:
            d, u, v = (b*b+h*a*a) % p, n*(b*b-h*a*a) % p, 2*h*a*b % p
            q1, q2 = ((u+d)**2+(v-2*d)**2) % p, ((u-d)**2+(v-2*d)**2) % p
            if q1 not in self.sq or q2 not in self.sq:
                continue
            if not d:
                allowed.update({None,(0,-self.m % p)})
                continue
            w = h*self.sq[q1]*self.sq[q2]*pow(d,-2,p) % p
            v = v*pow(d,-1,p) % p
            for signed_w in (w,-w):
                X = 2*(signed_w+v*v+self.k*v+self.l) % p
                Y = (2*X*v+self.k*X+self.m) % p
                assert (X,Y) in self.points
                allowed.add((X,Y))
        return allowed


def verify(n, m, gens):
    h = n*n - 1
    tors = (4*h*h,0)
    points = gens + [tors]
    sample = Fiber(n, next(p for p in primes(120) if p>2 and n*h*(h*h-4*n*n)%p))
    for x,y in points:
        assert y*y == x**3 + sample.A*x*x + sample.B*x + sample.C
    # Finite index not divisible by any prime dividing m. If a coefficient
    # vector belongs to ell E(Q), its reduction must do so at every good p.
    for ell in [p for p in primes(m) if m % p == 0]:
        domain = [range(ell)]*len(gens) + [range(2 if ell == 2 else 1)]
        unresolved = set(product(*domain)) - {(0,)*len(points)}
        for p in primes(127):
            if p == 2 or (n*h*(h*h-4*n*n)) % p == 0:
                continue
            fiber = Fiber(n,p)
            quotient = fiber.cosets(ell)
            basis = list(map(fiber.reduce, points))
            unresolved = {row for row in unresolved
                          if linear_image(fiber,basis,row,quotient) == quotient[None]}
            if not unresolved:
                break
        assert not unresolved, (n,ell,unresolved)
    possibilities = set(product(*([range(m)]*len(gens) + [range(2)])))
    cuts = []
    for p in primes(127):
        if p == 2 or (n*h*(h*h-4*n*n)) % p == 0:
            continue
        fiber = Fiber(n,p)
        quotient = fiber.cosets(m)
        desired = {quotient[P] for P in fiber.allowed()}
        basis = list(map(fiber.reduce,points))
        old = len(possibilities)
        possibilities = {row for row in possibilities if linear_image(fiber,basis,row,quotient) in desired}
        if len(possibilities) != old:
            cuts.append((p,len(possibilities)))
        if not possibilities:
            break
    assert not possibilities, (n,possibilities)
    print(n,'modulus',m,'remaining after each effective prime',cuts)


def linear_image(fiber,basis,row,quotient):
    P = None
    for G,a in zip(basis,row):
        P = fiber.add(P,fiber.multiple(G,a))
    return quotient[P]


if __name__ == '__main__':
    candidates = [n for n in range(2,225) if initial_test(n)]
    assert candidates == list(CASES), candidates
    print('After elementary filters:', candidates)
    for n, (m,gens) in CASES.items():
        verify(n,m,gens)
