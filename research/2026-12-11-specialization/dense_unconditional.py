"""Exact identity and divisibility checks for the genus-17 Hasse family."""
from math import prod, gcd
from sympy import symbols, sqrt, expand, primerange, factorint
m,n=symbols("m n")
s=sqrt(2)
A=m*m-288*n*n
B=n*(161*n-2*m)
assert expand(A-(m*m-2*(12*n)**2))==0
assert expand(A+B-((m-n)**2-2*(8*n)**2))==0
assert expand(A-B-((m+n)**2-2*(15*n)**2))==0
assert expand(A-B*s-(m+n*s)**2+(2+s)*n**2*(1+8*s)**2)==0
assert expand((1+8*s)*(1-8*s))==-127
assert factorint(161**2-4*288)=={17:1,31:1,47:1}
print("All four norm identities, nonvanishing constant and gcd bound verified.")
M=prod(primerange(3,1601))
for k in range(4):
    N=4*M*3**k
    for slope in (17,24,38,64,80):
        a=slope*N+1
        AA=a*a-288*N*N
        BB=N*(161*N-2*a)
        assert AA>0 and BB>0 and gcd(AA,BB)==1
        assert AA%2==1 and BB%16==8 and BB%M==0
        f=(1,(AA-BB)**2,AA**2+BB**2,AA**2+2*BB**2-2*AA*BB)
        assert all(x%8==1 and x%M==1 for x in f)
print("20 exact primitive examples checked including local witnesses at all primes <= 1600.")
