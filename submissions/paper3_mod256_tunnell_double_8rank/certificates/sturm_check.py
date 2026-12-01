"""Exact integer coefficient calculations, using only the Python standard library."""
from math import isqrt
from functools import lru_cache
import argparse

def check(limit):
    def unary(d,kind="all"):
        q=[0]*(limit+1)
        if kind=="all":q[0]=1
        for k in range(1,isqrt(limit//d)+1):
            if kind in ("odd","psi1","psi2") and k%2==0:continue
            if kind=="A" and k%8 not in (1,7):continue
            if kind=="C" and k%8 not in (3,5):continue
            value=2
            if kind=="psi1":value=k*(1 if k%4==1 else -1)
            if kind=="psi2":value=k*(1 if k%8 in (1,3) else -1)
            q[d*k*k]=value
        return q

    def add(*pairs):
        return [sum(a*x for (a,_),x in zip(pairs,row)) for row in zip(*(q for _,q in pairs))]

    def mul(f,g):
        v=[0]*(limit+1)
        pairs=[(j,y) for j,y in enumerate(g) if y]
        for i,x in enumerate(f):
            if not x:continue
            for j,y in pairs:
                if i+j>limit:break
                v[i+j]+=x*y
        return v

    u=lru_cache(None)(unary)
    odd=u(1,"odd")
    p1,p2=u(1,"psi1"),u(1,"psi2")
    ST=mul(mul(u(1),u(2)),add((2,u(32)),(-1,u(8))))
    S4=mul(u(1),mul(u(8),u(8)))
    S8=mul(u(1),mul(u(8),u(16)))
    H=add((2,ST),(-1,S4),(-4,S8),(-2,p1),(8,p2))
    H=[x if n%8==1 else 0 for n,x in enumerate(H)]
    Hodd=add((4,mul(odd,mul(u(8),u(32)))),(-3,mul(odd,mul(u(8),u(8)))),(-4,mul(odd,mul(u(8),u(16)))),(-2,p1),(8,p2))
    assert H==Hodd
    B=add((16,mul(odd,add((1,u(8,'odd')),(1,u(16,'odd')),(1,u(32,'odd'))))),
          (16,mul(u(1,'C'),add((1,u(8,'odd')),(1,u(32,'odd')),(1,u(64)),(1,u(128))))))
    C=add((32,mul(odd,u(8,'A'))),(32,mul(u(1,'A'),add((1,u(16,'odd')),(1,u(128)),(1,u(256))))),
          (32,mul(u(1,'C'),u(64,'odd'))))
    F64=mul(u(1),H)
    F128=add((1,F64),(-1,mul(mul(u(1),u(1)),B)))
    F256=mul(u(1),add((1,H),(-1,mul(u(16),add((1,B),(1,C)))),(64,p1),(64,p2)))
    for name,mod,f in [('F64',64,F64),('F128',128,F128),('F256',256,F256)]:
        assert not any(x%mod for x in f)
        print(name, "verified through",limit,"first defect at next power",next((i for i,x in enumerate(f) if x%(2*mod)),None))
    sparse=mul(odd,mul(u(32),u(32)))
    for n in range(1,limit+1,8):
        assert 2*ST[n]==4*sparse[n]-S4[n]-2*p1[n]
    print("Exact three-square alternative checked through",limit)
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument("bound",nargs="?",type=int,default=2048)
    check(ap.parse_args().bound)
