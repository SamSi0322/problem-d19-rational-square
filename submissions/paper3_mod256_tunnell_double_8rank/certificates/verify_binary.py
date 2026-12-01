"""Check the m=3 indicators and large-omega vanishing with exact integers.
Both norm counts are independently enumerated for small n, then by UFD
composition for larger test inputs. No third-party modules."""
from itertools import combinations
from math import isqrt,prod
from collections import Counter
from verify_redei import prime_list
def reps(n,D):
    out=[]
    for y in range(1,isqrt(n//D)+1):
        x=isqrt(n-D*y*y)
        if x*x+D*y*y==n and x%2==1:
            out.append((x,y))
    return sorted(out)
def norm_product(P,D):
    x,y=reps(P[0],D)[0]
    signed=[(x,y)]
    for p in P[1:]:
        a,b=reps(p,D)[0]
        signed=[(u*a-D*v*s*b,v*a+u*s*b) for u,v in signed for s in (1,-1)]
    return sorted((abs(u),abs(v)) for u,v in signed)
def sums(gauss,neg2):
    a=b=0
    for x,y in gauss:
        good=x%8 in (1,7)
        a+=64*((y%8==4) or (not good and y%8==0))
        b+=128*((good and (y%8==4 or y%16==0)) or (not good and y%16==8))
    for x,y in neg2:
        good=x%8 in (1,7)
        a+=64*((y%8!=0)+(not good))
        b+=128*((y%4==2 and (y//2)%8 in (1,7)) or (good and y%8==0))
    return a,b
def direct(n):
    odd=lambda k:k%2==1
    one=lambda k:k%8 in (1,7)
    three=lambda k:k%8 in (3,5)
    anyk=lambda k:True
    def coeff(d,fr,gs):
        ans=0
        for k in range(-isqrt(n//d),isqrt(n//d)+1):
            x=isqrt(n-d*k*k)
            if gs(k) and fr(x) and x*x+d*k*k==n: ans+=2 if x else 1
        return ans
    a=16*(sum(coeff(d,odd,odd) for d in (8,16,32))+sum(coeff(d,three,odd) for d in (8,32))+sum(coeff(d,three,anyk) for d in (64,128)))
    b=32*(coeff(8,odd,one)+coeff(16,one,odd)+coeff(128,one,anyk)+coeff(256,one,anyk)+coeff(64,three,odd))
    return a,b
def main():
    ps=[p for p in prime_list(400) if p%8==1][:10]
    tally=Counter(); cross=0
    for t in range(1,8):
        for P in combinations(ps,t):
            n=prod(P); i=norm_product(P,1); j=norm_product(P,2)
            ap,b=sums(i,j); k=sum(reps(p,2)[0][1]%4==2 for p in P)
            if n<=3000000:
                assert i==reps(n,1) and j==reps(n,2) and (ap,b)==direct(n)
                cross+=1
            if t>=3:
                assert (ap%256,b%256)==(128*(t==3 and k==2),128*(t==3 and k==3))
            tally[t]+=1
    print("UFD sign-composition tests by omega:",sorted(tally.items()),"direct small-integer crosschecks:",cross)
if __name__=='__main__': main()
