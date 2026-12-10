"""Independently evaluate all three squareclass identities on product-square inputs."""
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt, lcm, prod
from sympy import factorint


@lru_cache(None)
def squarefree(value):
    return int(prod(p for p, e in factorint(value).items() if e % 2))


def check(x, y, length, stats):
    if gcd(x,y,length) != 1:
        return
    vectors = ((x,y),(x-length,y),(x-length,y-length),(x,y-length))
    norms = [a*a+b*b for a,b in vectors]
    total = prod(norms)
    r = isqrt(total)
    if total == 0 or r*r != total:
        return
    re,im = 1,0
    for a,b in vectors:
        re,im = re*a-im*b, re*b+im*a
    assert re*re+im*im == total
    use_plus = r+re>0
    n = squarefree(2*(r+re if use_plus else r-re))
    t = x*x+y*y-length*(x+y)
    odd = n//gcd(n,2)
    d = squarefree(gcd(norms[0],length))
    b = (1+length%2)*odd//gcd(odd,t)
    labels = [squarefree(value) for value in norms]
    assert gcd(*labels)==d and lcm(*labels)==d*b and prod(labels)==d**4*b**2
    assert all(k==1 for k in labels) == (d==b==1)
    stats.update(["applicable"])
    for label, flag in (("no rational distance",1 not in labels),
                        ("both defects",d>1 and b>1),("even L and odd X,Y",length%2==0 and x%2 and y%2),
                        ("even kernel",n%2==0),("circumcircle",t==0),("minus chart",not use_plus)):
        if flag:
            stats.update([label])


if __name__=="__main__":
    counts = Counter()
    for length in range(1,36):
        for x in range(-25,26):
            for y in range(-25,26):
                check(x,y,length,counts)
    assert counts["applicable"]==2971 and counts["no rational distance"]==2873
    for label,count in sorted(counts.items()):
        print(f"{label}: {count}")
