"""Certify local Hilbert symbols using disks on the homogeneous u-line."""
from collections import Counter

FORMS = (
    (8714304, -35241914736, 35629542741997),
    (2*8714304, 0, -2*36067977370225),
    (3*2904768, 3*11747304912, -3*36504656764741),
)
ALPHA = 1085

def valuation(n, p):
    if not n:
        return 10**9
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v

def quad_class(n,p):
    v=valuation(n,p)
    u=n//p**v
    unit=u%8 if p==2 else pow(u%p,(p-1)//2,p)
    return v%2,unit

def hilbert(c,p):
    v,u=c
    w,t=quad_class(ALPHA,p)
    if p==2:
        parity=((u-1)//2)*((t-1)//2) + v*((t*t-1)//8) + w*((u*u-1)//8)
        return (-1)**(parity%2)
    parity=(u==p-1)*w + (t==p-1)*v + v*w*((p-1)//2)
    return (-1)**(parity%2)

def decide(p, wanted):
    stats=Counter()
    def walk(forms,a,k):
        stats['depth']=max(stats['depth'],k)
        known=[]
        step=p**k
        for A,B,C in forms:
            value=(A*a+B)*a+C
            if not value:
                continue
            # q(a+step*t)-q(a)=step*(2Aa+B)*t+step^2*A*t^2.
            cutoff=valuation(value,p)+(3 if p==2 else 1)
            if valuation(step*(2*A*a+B),p)>=cutoff and valuation(step*step*A,p)>=cutoff:
                known.append(quad_class(value,p))
        if any(hilbert(c,p)==wanted for c in known):
            stats['desired']+=1
            return
        if len(set(known))>1:
            stats['incompatible']+=1
            return
        assert len(known)<3, (p,a,k,known)
        assert k<16, (p,a,k,known)
        for j in range(p):
            walk(forms,a+step*j,k+1)
    walk(FORMS,0,0)
    walk([(c,b,a) for a,b,c in FORMS],0,1)
    print(f"{p:>2} {wanted:2d}  max depth {stats['depth']}, certified disks {stats['desired']}, incompatible disks {stats['incompatible']}")
for prime in (2,3,5,7,31,41):
    decide(prime,-1 if prime==5 else 1)
