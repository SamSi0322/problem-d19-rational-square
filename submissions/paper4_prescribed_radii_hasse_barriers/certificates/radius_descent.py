"""Complete global squareclass obstruction for the fixed radius 71/120."""
from math import gcd


def forms(A,B):
    return [(1,0,1),((A+B)**2,0,(A-B)**2),
            (A*A+B*B,-4*A*B,A*A+B*B),
            (A*A+2*B*B+2*A*B,-4*A*B,A*A+2*B*B-2*A*B)]


def survivors(A,B,d,p,k):
    M=p**k
    squares={x*x%M for x in range(M)}
    candidates=[(u,1) for u in range(M)]+[(1,v) for v in range(0,M,p)]
    counts=[len(candidates)]
    for a,b,c in forms(A,B):
        candidates=[(u,v) for u,v in candidates if d*(a*u*u+b*u*v+c*v*v)%M in squares]
        counts.append(len(candidates))
    return counts


if __name__ == '__main__':
    assert gcd(71,120)==1
    A,B=71,120
    print('d, prime, exponent, chart sizes initially and after each condition')
    for d,p,k in [(1,23,1),(2,23,1),(5,5,3),(10,5,3)]:
        counts=survivors(A,B,d,p,k)
        print(d,p,k,counts)
        assert counts[-1]==0
    # Denominators 120*3**(1100*j) stay in the same congruence classes.
    assert all(pow(3,1100,M)==1 for M in (23,125))
