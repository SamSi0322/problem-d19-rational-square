"""Independent exact checks for the local and real calculations in finite_sieve_limit.md."""
from fractions import Fraction
from math import gcd
from sympy import QQ_I


def plus(P, Q, n):
    x, y = P
    X, Y = Q
    if P == Q:
        m=(3*x*x-n*n)/(2*y)
    else:
        m=(Y-y)/(X-x)
    z=m*m-x-X
    return z, m*(x-z)-y


def qvalues(s, w):
    i = QQ_I(0, 1)
    A, B, D = s*s-2*s-1, s*s+2*s-1, s*s+6*s-1
    F = A*B
    assert w*w == s*D
    rho = s*s+1
    P0 = rho*rho, 2*rho*(2*s)*(s*s-1)
    W0 = i*B*B, (i-1)*rho*B*B
    Q = B*D, 4*B*B*w
    for x, y in [P0, W0, Q]:
        assert y*y == x*(x*x-F*F)
    W = plus(W0, plus(Q, Q, F), F)
    z = W[0]
    coordinate = (1+i)*z/(z-i*F)
    offset = z-i*F
    H = (offset.x**2+offset.y**2)/2
    differences = [coordinate-c for c in [0,1,i,1+i]]
    squares = [c.x**2+c.y**2 for c in differences]
    def norm(c):
        return c.x**2+c.y**2
    assert squares == [norm(z)/H, norm(z+F)/(2*H), norm(z-F)/(2*H), F.x**2/H]
    return coordinate, H


def branch_values(s, w, i, modulus):
    A, B, D = s*s-2*s-1, s*s+2*s-1, s*s+6*s-1
    F = A*B
    assert (w*w - s*D) % modulus == 0
    assert (i*i+1) % modulus == 0
    residues = []
    for j in (i,-i):
        x0, y0 = j*B*B, (j-1)*(s*s+1)*B*B
        xq, yq = B*D, 4*B*B*w
        slope = (3*xq*xq-F*F)*pow(2*yq,-1,modulus) % modulus
        x2 = (slope*slope-2*xq) % modulus
        y2 = (slope*(xq-x2)-yq) % modulus
        slope = (y2-y0)*pow(x2-x0,-1,modulus) % modulus
        z = (slope*slope-x2-x0) % modulus
        residues.append((z-j*F) % modulus)
    return (*residues, residues[0]*residues[1]*pow(2,-1,modulus) % modulus)


if __name__ == "__main__":
    # Doubling directly on X=s+2, y²=X³-13X+18.
    X, Y = Fraction(-2), Fraction(6)
    m = (3*X*X-13)/(2*Y)
    assert m*m-2*X == Fraction(577,144)
    assert gcd(577,144) == 1
    coordinate,H = qvalues(QQ_I(-4),QQ_I(6))
    assert (coordinate*85490671986064 == QQ_I(62290030279967,19930414914137))
    assert 0 < coordinate.x < 1 and 0 < coordinate.y < 1 and H > 0
    for s,w,answer in [(2,405,(817,348,29)),(31,318,(63,638,754))]:
        assert branch_values(s,w,41,841) == answer
    assert (754-29)//29 == 25
    print("Nontorsion on C: shifted X(2G)=577/144.")
    print("Real check: s=-4, w=6, F=161, reconstructed coordinates strictly inside.")
    print("Independent simple zero: H mod 841 = 29,754, with derivative 25 mod 29.")
