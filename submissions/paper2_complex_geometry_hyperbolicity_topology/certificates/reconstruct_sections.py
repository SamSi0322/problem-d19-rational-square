"""Reconstruct the seven rational sections from the modular coefficient lists."""
from pathlib import Path
from math import gcd, lcm, isqrt
import sys
from fractions import Fraction
from collections import defaultdict
from functools import reduce

def read_sections(path):
    sections = []
    for line in path.read_text().splitlines():
        if line == "section":
            sections.append({})
        else:
            c,l,m,v = map(int,line.split())
            sections[-1][c,l,m]=v
    return sections

def reconstruct(x,M):
    bound=isqrt(M//2)
    a,b,c,d=M,x,0,1
    while b>bound:
        q=a//b
        a,b,c,d=b,a-q*b,d,c-q*d
    assert 0<abs(d)<=bound and gcd(b,d)==1
    return Fraction(b,d)

directory=Path(sys.argv[1])
files=sorted((int(f.name), f) for f in directory.iterdir() if f.name.isdecimal())
data=[(p,read_sections(f)) for p,f in files]
assert len(data)>=15
for j in range(len(data[0][1])):
    res = defaultdict(int)
    M=1
    for p, source in data[:-4]:
        current=source[j]
        for key in current.keys()|res.keys():
            value=res[key]
            res[key]=value+M*((current.get(key,0)-value)*pow(M,-1,p)%p)
        M*=p
    q={key:reconstruct(value,M) for key,value in res.items()}
    for p,source in data[-4:]:
        for key,value in q.items():
            assert (value.numerator-value.denominator*source[j].get(key,0))%p==0
    den=lcm(*(a.denominator for a in q.values()))
    print("section")
    for key,value in sorted(q.items()):
        print(*key,int(den*value))
