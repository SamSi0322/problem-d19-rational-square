"""Split local filter for every projective reduction of the marked quartic seed."""
from itertools import product
from split_cosets import table

def classify(p,n):
    sq={y*y%p for y in range(p)}
    positive_i=next(i for i in range(1,p) if i*i%p==p-1)
    def cm(P):
        return None if P is None else (-P[0]%p, positive_i*P[1]%p)
    def add(P,Q):
        if P is None: return Q
        if Q is None: return P
        x,y=P
        a,b=Q
        if x==a:
            if (y+b)%p==0: return None
            slope=(3*x*x-n*n)*pow(2*y,-1,p)%p
        else: slope=(y-b)*pow(x-a,-1,p)%p
        z=(slope*slope-x-a)%p
        return (z,(slope*(x-z)-y)%p)
    group=[None]+[(x,y) for x,y in product(range(p),repeat=2) if (y*y-x**3+n*n*x)%p==0]
    seeds={(positive_i*k*k%p,(positive_i-1)*h*k%p) for k,h in product(range(p),repeat=2) if (2*h*h-k**4-n*n)%p==0}
    if 2 in sq: seeds.add(None)
    def descent(P):
        if P is None: return 0
        x,y=P
        return (2*int((x if x else -n*n)%p not in sq)
                  + int((x-n if x!=n else 2*n*n)%p not in sq))
    def signs(P,eta):
        if P is None: return {n%p in sq}
        val=(P[0]-n*eta)*pow(n,-1,p)%p
        return {False,True} if val==0 else {val in sq}
    def good(P,Q):
        return any((a==b)==(2 in sq) for a in signs(P,positive_i) for b in signs(Q,-positive_i))
    allbits = {(r,s) for r,s in product(range(4),repeat=2)}
    permitted=set()
    specific={}
    for U in sorted(seeds,key=lambda u: u or (-1,-1)):
        assert U in group and cm(U) in group
        local=set()
        for R,S in product(group,repeat=2):
            a=add(add(U,R),cm(S))
            j=cm(S)
            minusj=(j[0],(-j[1])%p) if j is not None else None
            b=add(add(cm(U),R),minusj)
            if good(a,b): local.add((descent(R),descent(S)))
        permitted.update(local)
        specific[U] = tuple(sorted(allbits-local))
    return len(seeds), sorted(allbits-permitted), specific

if __name__=='__main__':
    for p in [5,13,17,37,41]:
        nonsquare=next(k for k in range(2,p) if pow(k,(p-1)//2,p)==p-1)
        for n in [1,nonsquare]:
            count,excluded,perseed=classify(p,n)
            print(f'p={p} n={n} seed images={count} forbidden (R,S) Kummer codes={excluded}')
            print(' exceptions for individual seeds:',[(u,v) for u,v in perseed.items() if v])
