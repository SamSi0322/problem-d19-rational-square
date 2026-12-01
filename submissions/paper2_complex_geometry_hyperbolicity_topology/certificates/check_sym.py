"""Pole-obstruction matrices for the resolved product quotient, Paper 2, Theorem 2.3.
Python 3 standard library; no companion inputs. Coefficients in F_p.
"""
from math import comb
from itertools import product

def check(p):
    im = next(x for x in range(p) if x*x % p == p-1)
    def div(a,b): return a*pow(b%p,-1,p)%p
    def mul(f,g):
        return [sum(f[k]*g[j-k] for k in range(j+1))%p for j in range(4)]
    def power(alpha2,beta):
        # (1+beta*h)^(alpha2/2) through degree 3
        s=[1]
        for j in range(1,4):
            s.append(div(s[-1]*beta*(alpha2-2*(j-1)),2*j))
        return s
    def local(a,e,i,n,k,c):
        h=[(a+x)//2 for x in e]
        v=[1,0,0,0]
        if k==4:
            r=2*sum(h)-3*a-sum(e)-2*i
            const=pow(-2,a,p)
            for j in range(4): v=mul(v,power(e[j]-2*h[j],-c[j]))
        else:
            r=a+e[k]-2*h[k]
            const=pow(2,a,p)
            v=[(comb(i,j)*pow(c[k],i-j,p))%p if j<=i else 0 for j in range(4)]
            for j in range(4):
                if j==k: continue
                diff=(c[k]-c[j])%p
                const=const*pow(diff,-h[j],p)%p
                v=mul(v,power(e[j]-2*h[j],pow(diff,-1,p)))
        return [(r+2*j,const*x%p) for j,x in enumerate(v) if r+2*j<n and x%p]
    def basis(a,e):
        return range(1+(2*sum((a+x)//2 for x in e)-3*a-sum(e))//2)
    out=[]
    for m in range(2,7):
        dim=rank=0
        for e in product(range(2),repeat=4):
            cols=[(a,i,j) for a in range(m+1) for i in basis(a,e) for j in basis(m-a,e)]
            if not cols: continue
            dim+=len(cols); rows={}
            for col,(a,i,j) in enumerate(cols):
                b=m-a
                for k in range(5):
                    F=local(a,e,i,m,k,[0,1,im,1+im])
                    G=local(b,e,j,m,k,[0,1,-im,1-im])
                    for r,f in F:
                        for t,g in G:
                            for l in range(b+1):
                                exp=r+t+2*l-m
                                if exp>=0: break
                                assert exp%2==0
                                row=rows.setdefault((k,l,exp,t+b-l),[0]*len(cols))
                                row[col]=(row[col]+f*g*comb(b,l))%p
            piv={}
            for row in rows.values():
                for j in range(len(cols)):
                    if not row[j]: continue
                    if j not in piv:
                        piv[j]=[div(x,row[j]) for x in row];break
                    row=[(x-row[j]*y)%p for x,y in zip(row,piv[j])]
            rank+=len(piv)
        out.append((dim,rank))
    return out
if __name__=='__main__':
    for p in (113,257):
        result=check(p)
        print(p,result)
        assert result==[(9,9),(0,0),(40,40),(32,32),(120,120)]
