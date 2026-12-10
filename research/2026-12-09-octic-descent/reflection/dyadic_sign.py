def sqrt_one(u, N):
    # Root congruent to 1 mod 4, determined modulo 2^(N-1).
    assert u % 8 == 1
    x=1
    for i in range(3,N):
        if (x*x-u) & (1<<i): x += 1<<(i-1)
    assert (x*x-u) % (1<<N)==0
    return x

def sc(x):
    assert x
    v=(x & -x).bit_length()-1
    return (v%2, (x>>v)%8)

from itertools import product
nchecks=0
for l,L,i,j,case in product(range(2,9),range(2,9),[1,3,5,7],[1,3,5,7],(1,7)):
    e=2**l*i;f=2**L*j; t=sqrt_one((1-2*e*e)*(1-2*f*f),60)
    k,kp=(e,f) if case==7 else (sqrt_one(1-e*e,60),sqrt_one(1-f*f,60))
    ds=sc((1+k)*(1+kp)); direct=[sc(z*(1+k)*(1+kp))==(0,1) for z in (1-t,1+t)]
    small,big=sorted((l,L)); expect=(small==2 and big==3) or (small>=3 and big>=small+2)
    assert direct == [expect,False] and ds==(0,5 if (l==2)^(L==2) else 1)
    nchecks+=1
print(nchecks,'dyadic cases agree with classification')
