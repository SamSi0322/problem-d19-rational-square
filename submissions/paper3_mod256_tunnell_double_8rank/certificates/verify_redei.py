"""Independent Paper 3 census. Requires Python >=3.9 and PARI/GP on PATH.
GP qfbclassno with default flag is proven for |D|<2*10**10 (all calls below).
The additional ideal-class tests use bnfcertify and idealisprincipal.
"""
from collections import Counter
from itertools import combinations
from math import prod, isqrt
from subprocess import run


def prime_list(bound):
    sieve = bytearray([1]) * (bound + 1)
    for p in range(2, isqrt(bound) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((bound - p*p)//p + 1)
    return [p for p in range(7,bound+1) if sieve[p] and p % 8 in (1,7)]


def products(bound, length, prime_bound):
    primes = prime_list(prime_bound)
    def visit(prefix, start, remain, budget):
        if not remain:
            yield tuple(prefix)
            return
        for i in range(start, len(primes)):
            p = primes[i]
            if p**remain > budget:
                break
            yield from visit(prefix+[p], i+1, remain-1, budget//p)
    yield from visit([],0,length,bound)


def ker(primes):
    rows=[]
    for i,p in enumerate(primes):
        row=0
        for j,q in enumerate(primes):
            if i != j and pow(q,(p-1)//2,p) != 1:
                row ^= (1<<j) | (1<<i)
        rows.append(row)
    out=[(0,0)]
    for i,row in enumerate(rows):
        out+= [(a^(1<<i),b^row) for a,b in out]
    return [v for v,b in out if b==0]


def split(primes, v):
    return prod((p if p%8==1 else -p) for i,p in enumerate(primes) if v>>i&1)


def gp(lines):
    result=run(['gp','-fq'], input='\n'.join(lines)+'\n',capture_output=True,text=True,check=True)
    assert not result.stderr, result.stderr
    return result.stdout.splitlines()


def v2(n):
    return (n & -n).bit_length()-1


def main():
    floor = {prod(P):P for t in range(1,5) for P in products(20000,t,20000)}
    limits = [(5000,5000),(30000,30000),(100000,100000),(5000000,1200),(50000000,1200)]
    census = {prod(P):P for t,(bound,cap) in enumerate(limits,1)
              for P in products(bound,t,cap) if prod(P)%8==1 and len(ker(P))==2}
    higher = {prod(P):P for t in range(2,5) for P in products(100000,t,100000)
              if prod(P)%8==1 and len(ker(P))>2}
    family=census|floor|higher
    data=gp([f'print(qfbclassno(-4*{n})," ",qfbclassno(-8*{n}))' for n in family])
    h={n:tuple(map(int,row.split())) for n,row in zip(family,data)}
    counts=Counter()
    examples={}
    for n,P in floor.items():
        c=(len(ker(P))).bit_length()-1
        a,b=h[n]
        assert v2(a)>=len(P)+c-(2 if n%8==7 else 0) and v2(b)>=len(P)+c
        counts['all']+=1
        counts['c>=2']+=c>=2
    print("floor:",sorted(counts.items()))
    counts=Counter()
    for n,P in census.items():
        t=len(P); w=ker(P)[1]; d=split(P,w)
        assert (sum(h[n]) - (1<<(t+1))*((d-1)//8))%(1<<(t+2))==0, n
        counts[t]+=1
    print('master law by t:', sorted(counts.items()))
    print('signatures tested:',sorted(Counter((len(P),sum(p%8==7 for p in P)) for P in census.values()).items()))
    # h(-4n) units for all-1 signatures (Thm 4.2(ii)).
    for n,P in census.items():
        if all(p%8==1 for p in P):
            e=0
            for p in P:
                v=next(v for v in range(2,isqrt(p//2)+1,2) if isqrt(p-2*v*v)**2==p-2*v*v)
                e^=v%4==2
            t=len(P); a,b=h[n]
            assert (a>>(t+1))%2==e
            assert (b>>(t+1))%2==(e^((n-1)//8%2))
    # Class of p_2: trivial in C/4C iff each coordinate is divisible by gcd(4,cyc_i).
    # Also record both r_8 for a counterexample to naive scalar 8-rank formulas.
    pre='f(s)={my(B=bnfinit(x^2+s),g=[],h,e,v,r);if(!bnfcertify(B),error("uncertified"));v=bnfisprincipal(B,idealprimedec(B,2)[1],0);h=B.cyc;r=sum(i=1,#h,h[i]%8==0);e=prod(i=1,#h,v[i]%gcd(4,h[i])==0);return([e,r])};'
    lines=gp([pre]+[f'print(concat(f({n}),f({2*n})))' for n in higher])
    witnesses=Counter()
    for n,P in sorted(higher.items()):
        line=lines[list(higher).index(n)]
        lifts4,r4,lifts8,r8=map(int,line.strip('[]').split(','))
        W=ker(P)
        twist = any(split(P,w)%16==9 for w in W)
        if not twist:
            assert lifts4==lifts8,(n,P,line)
        else:
            assert not (lifts4 and lifts8),(n,P,line)
        witnesses[(len(P),len(W).bit_length()-1,twist,lifts4,lifts8)]+=1
        key=(tuple(p%16 for p in P),tuple(W),r4)
        if key in examples and examples[key][1]!=r8:
            if 'contrast' not in examples: examples['contrast']=(key,examples[key],(n,r8))
        else: examples[key]=(n,r8)
    print("higher corank independent dyadic tests:",len(higher),sorted(witnesses.items()))
    print('same residues, kernel and r8(-4n), different r8(-8n):',examples.get('contrast'))
if __name__=='__main__':
    main()
