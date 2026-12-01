"""Independent divisor-sum evaluation from the exact Jacobi identity, and reduced forms."""
from math import isqrt,gcd
from escape import bin120,tunnell,sieve

def h(D):
    """Primitive reduced positive forms with discriminant D<0 and usual tie signs."""
    out=0
    for a in range(1,isqrt((-D)//3)+1):
        for b in range(-a,a+1):
            u=b*b-D
            if u%(4*a):continue
            c=u//(4*a)
            if a>c or (b<0 and (abs(b)==a or a==c)):continue
            if gcd(gcd(a,b),c)==1:out+=1
    return out

def odd_split_product(m,spf):
    score=1
    while m>1:
        p=spf[m];e=0
        while m%p==0:e+=1;m//=p
        if p%4==3 and e%2:return 0
        if p%4==1:score*=e+1
    return score

def divisor_sum(n,spf):
    return sum(odd_split_product((n-y*y)//32,spf) for y in range(1,isqrt(n-1)+1,2) if (n-y*y)%32==0)

if __name__=='__main__':
    candidates=[27329,29761,39521,49201,149249,1073569]
    bound=max(candidates);b=bin120(bound);spf=sieve(bound)
    for n in candidates:
        T=tunnell(n,b);H4=h(-4*n);H8=h(-8*n);score=divisor_sum(n,spf)
        assert -4*H4+32*score==2*T
        print(n,"h(-4n),h(-8n),divisor sum,T,2T mod512:",H4,H8,score,T,2*T%512)
