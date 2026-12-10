"""Compare genus-one jet determinants with the group law on the D19 curve E_161."""
from math import gcd

KERNEL = 161
ORDERS = (7, 8, 9, 10, 12)


def add(p, u, v):
    if u is None or v is None:
        return v if u is None else u
    x, y = u
    w, z = v
    if x == w and (y + z) % p == 0:
        return None
    if u == v:
        s = (3*x*x - KERNEL**2)*pow(2*y, -1, p) % p
    else:
        s = (z-y)*pow(w-x, -1, p) % p
    h = (s*s-x-w) % p
    return h, (s*(x-h)-y) % p


def multiply(p, u, m):
    v = None
    while m:
        if m % 2:
            v = add(p, v, u)
        u = add(p, u, u)
        m //= 2
    return v


def basis(m):
    # Monomials x^a*y^b of pole order 2a+3b at infinity, b=0,1.
    return [({(a,b):1}) for b in range(2)
            for a in range((m - 3*b)//2 + 1)]


def derivative(f, p):
    # The invariant nonvanishing field D on y²=x³+A*x has D x=2y, D y=3x²+A.
    A = -KERNEL**2
    g = {}

    def add_term(exponent, coefficient):
        g[exponent] = (g.get(exponent, 0) + coefficient) % p

    for (a,b), c in f.items():
        if b == 0:
            if a:
                add_term((a-1,1), 2*a*c)
        else:
            add_term((a+2,0), (2*a+3)*c)
            add_term((a,0), (2*a+1)*A*c)
    return g


def evaluate(f, x, y, p):
    return sum(c*pow(x,a,p)*pow(y,b,p) for (a,b),c in f.items()) % p


def singular(matrix, p):
    n = len(matrix)
    for j in range(n):
        pivot = next((k for k in range(j,n) if matrix[k][j]), None)
        if pivot is None:
            return True
        matrix[j], matrix[pivot] = matrix[pivot], matrix[j]
        inv = pow(matrix[j][j], -1, p)
        for k in range(j+1,n):
            t = matrix[k][j]*inv % p
            if t:
                matrix[k] = [(a-t*b) % p for a,b in zip(matrix[k],matrix[j])]
    return False


def test(p):
    points = [(x,y) for x in range(p) for y in range(p)
              if (y*y-x**3+KERNEL**2*x)%p == 0]
    checks = 0
    flex = 0
    for m in ORDERS:
        rows = [basis(m)]
        assert len(rows[0]) == m
        for _ in range(1,m):
            rows.append([derivative(f,p) for f in rows[-1]])
        for point in points:
            matrix = [[evaluate(f,*point,p) for f in row] for row in rows]
            observed = singular(matrix,p)
            assert observed == (multiply(p,point,m) is None)
            checks += 1
            flex += int(observed)
    # P=(-63,1176) from the D19 ratio coset has reduction not killed by
    # any possible rational torsion order for at least one listed prime.
    P = (-63 % p,1176 % p)
    assert P in points
    nontorsion_witness = all(multiply(p,P,m) is not None for m in ORDERS)
    print(f"p={p} group_size={len(points)+1} finite_jet_checks={checks} "
          f"zero_determinants={flex} nontorsion_witness={nontorsion_witness}")
    return nontorsion_witness


if __name__ == "__main__":
    allowed = sorted(set(k for m in ORDERS for k in range(1,m+1) if m%k==0))
    geometric_points = sum(sum(gcd(gcd(x,y),k)==1 for x in range(k)
                               for y in range(k)) for k in allowed)
    assert geometric_points == 408
    print(f"allowed_orders={allowed} geometric_points={geometric_points}")
    results = [test(p) for p in (101,103,107,109)]
    assert any(results)
