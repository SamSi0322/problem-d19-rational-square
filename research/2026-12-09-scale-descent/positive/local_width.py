"""Finite reduction of the shifted Gaussian norm equation at odd p=3 mod 8."""
from itertools import product
from functools import lru_cache
from collections import Counter

class GaussianField:
    def __init__(self,p):
        self.p=p
    def add(self,u,v):
        p=self.p
        return (u%p+v%p)%p+p*((u//p+v//p)%p)
    def negate(self,u):
        p=self.p
        return -u%p+p*(-(u//p)%p)
    @lru_cache(None)
    def mul(self,u,v):
        p=self.p; a,b=u%p,u//p;c,d=v%p,v//p
        return (a*c-b*d)%p+p*((a*d+b*c)%p)
    def norm(self,u):
        p=self.p
        return ((u%p)**2+(u//p)**2)%p
    def divide(self,u,v):
        p=self.p; a,b=v%p,v//p
        inv=pow(self.norm(v),-1,p)
        return self.mul(u,a*inv%p+p*((-b*inv)%p))
    def sub(self,u,v):
        return self.add(u,self.negate(v))
    def ecadd(self,P,Q):
        if P is None:return Q
        if Q is None:return P
        x,y=P;z,w=Q;p=self.p
        if x==z:
            if self.add(y,w)==0:return None
            slope=self.divide(self.sub(self.mul(3%p,self.mul(x,x)),1),self.add(y,y))
        else:slope=self.divide(self.sub(w,y),self.sub(z,x))
        a=self.sub(self.sub(self.mul(slope,slope),x),z)
        return (a,self.sub(self.mul(slope,self.sub(x,a)),y))

def inspect(p):
    assert p%8==3
    f=GaussianField(p); squares={k*k%p for k in range(p)}
    pts=[None]+[(x,y) for x,y in product(range(p),repeat=2) if (y*y-x**3+x)%p==0]
    assert len(pts)==p+1
    doubles={f.ecadd(P,P) for P in pts}
    def cm(P):return None if P is None else (f.negate(P[0]),p*P[1])
    even={f.ecadd(A,cm(B)) for A,B in product(doubles,repeat=2)}
    assert len(even)==len(doubles)**2
    result={}
    for n in (1,-1):
        seeds=set()
        for u,v in product(range(p),repeat=2):
            if (v*v-u*u-n)%p:continue
            for h in range(p):
                if (h*h-u*u-v*v)%p:continue
                k=(u+v)**2%p
                W=(p*k,(-h*k)%p+p*(h*k%p))
                assert f.mul(W[1],W[1])==f.sub(f.mul(W[0],f.mul(W[0],W[0])),W[0])
                seeds.add(W)
        for e,Ts in enumerate(([None,(0,0)],[(n%p,0),(-n%p,0)])):
            values=set()
            for S,D,T in product(seeds,even,Ts):
                W=f.ecadd(f.ecadd(S,D),T)
                if W is None:
                    values.add('boundary')
                else:
                    v=(f.norm(f.sub(W[0],p*(n%p)))*pow(2,-1,p))%p
                    values.add('boundary' if v==0 else 'square' if v in squares else 'nonsquare')
            result[n,e]=values
    return result

if __name__=='__main__':
    for p in [3,11,19,43,59]:
        r=inspect(p)
        print(p,*[(k,sorted(v)) for k,v in r.items()])
        if p in (3,11):
            assert r[1,1]==r[-1,0]=={'nonsquare'}
