from math import isqrt
from escape import bin120,sieve,tunnell,factors
from collections import Counter
import csv
from pathlib import Path
def leg(a,p):
    if a%p==0:return 0
    return 1 if pow(a,(p-1)//2,p)==1 else -1
def eps(p):
    for b in range(2,isqrt(p//2)+1,2):
        a=isqrt(p-2*b*b)
        if a*a+2*b*b==p:return 1 if b%4==0 else -1
    raise ValueError(p)
def normgen(p):
    b=0
    while True:
        a=isqrt(p+2*b*b)
        if a*a-2*b*b==p:return a,b
        b+=1
def sqrttwo(p):
    return next(s for s in range(1,p) if s*s%p==2)
def lambda2(p,q):
    if p%8==7:
        if leg(p,q)==-1:p,q=q,p
        a,b=normgen(p)
        return leg(a+b*sqrttwo(q),q)==1
    if leg(p,q)==-1:return eps(p)==eps(q)
    if eps(p)!=1 or eps(q)!=1:return False
    a,b=normgen(p)
    return leg(a+b*sqrttwo(q),q)==1
def run():
    limit=100000;r=bin120(limit);spf=sieve(limit);prime=Counter();ct=Counter();cross=Counter()
    for p in range(17,limit+1,16):
        if spf[p]!=p or eps(p)!=1:continue
        T=tunnell(p,r)
        for cut in (25000,50000,100000):
            if p<=cut:
                for tag in ['all']+(['slice'] if p%80 in (1,49) else []):
                    prime[cut,tag,0]+=1
                    for m in (32,64,128):
                        prime[cut,tag,m]+=bool(T%m)
                    prime[cut,tag,'T!=0']+=bool(T)
    print('primes eligible / T mod 32 / T mod64 / T mod128 / T nonzero')
    for cut in (25000,50000,100000):
        for tag in ['all','slice']:print(cut,tag,[prime[cut,tag,m] for m in [0,32,64,128,'T!=0']])
    with open(Path(__file__).with_name('census100k.csv')) as f:
        for row in csv.DictReader(f):
            n=int(row['n']);T=int(row['T']);s4=int(row['s4']);fac=factors(n,spf)
            if len(fac)==1:
                label='prime';s2=2;lam=eps(n)==1
            elif len(fac)==2:
                p,q=fac;label='77' if p%8==7 else '11';s2=2 if p%8==7 or leg(p,q)==-1 else 4
                lam=lambda2(p,q)
            else:
                A=[[int(i!=j and leg(b,a)==-1) for j,b in enumerate(fac)] for i,a in enumerate(fac)]
                for i,rr in enumerate(A):rr[i]=sum(rr)%2
                ker=[x for x in range(1<<len(fac)) if all(sum(t*(x>>i&1) for i,t in enumerate(rr))%2==0 for rr in A)]
                s2=2*(len(ker).bit_length()-1)
                if s2!=2:continue
                label='triple';lam=s4==2
            if lam:
                for cut in (50000,100000):
                    if n<=cut:
                        key=cut,label,s2;ct[key,0]+=1
                        for m in (32,64,128):ct[key,m]+=bool(T%m)
    for key in sorted(set(key for key,_ in ct)):print(key,[ct[key,m] for m in (0,32,64,128)])
if __name__=='__main__':run()
