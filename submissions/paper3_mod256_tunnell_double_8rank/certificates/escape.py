"""Search the paper's squarefree A_(1,80) by the exact signed Tunnell count."""
from math import isqrt
from collections import Counter
from argparse import ArgumentParser

def bin120(limit):
    r=[0]*(limit+1)
    for y in range(1,isqrt(limit)+1,2):
        for x in range(isqrt((limit-y*y)//2)+1):
            r[y*y+2*x*x]+=4 if x else 2
    return r

def tunnell(n,r):
    return r[n]+2*sum((-1 if z%2 else 1)*r[n-8*z*z]
                       for z in range(1,isqrt(n//8)+1))

def sieve(limit):
    spf=list(range(limit+1))
    for p in range(2,isqrt(limit)+1):
        if spf[p]==p:
            for k in range(p*p,limit+1,p):
                if spf[k]==k: spf[k]=p
    return spf

def factors(n,spf):
    primes=[]
    while n>1:
        p=spf[n]; n//=p
        if n%p==0 or p%8 not in (1,7): return []
        primes.append(p)
    return primes

def run(limit):
    r=bin120(limit)
    spf=sieve(limit)
    hit={}
    counts=Counter()
    first4=None
    for n in range(17,limit+1,16):
        if n%80 not in (1,49): continue
        fac=factors(n,spf)
        if not fac: continue
        val=tunnell(n,r)
        if len(fac)>=4 and first4 is None: first4=(n,fac)
        for modulus in [128,256]:
            if val and val%modulus==0 and modulus not in hit:
                hit[modulus]=(n,fac,val)
        if n<=100000:
            counts[(len(fac),val==0,val%64==0,val%128==0)]+=1
    print("first four primes",first4)
    print("first nonzero T divisible by each modulus",hit)
    print("index=(omega, T==0, 64|T, 128|T) through 100000",sorted(counts.items()))
    return hit
if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('bound',nargs='?',type=int,default=1073569)
    run(parser.parse_args().bound)
