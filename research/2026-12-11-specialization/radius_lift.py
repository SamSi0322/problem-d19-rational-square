"""Symbolic checks for the fixed-distance local criterion and its dense family."""
from sympy import symbols, expand, factor, resultant, discriminant, sqrt, cancel
from itertools import combinations
u,v,A,B,p,h,j,b,w,m,n=symbols("u v A B p h j b w m n")
f=[u*u+v*v,(A+B)**2*u*u+(A-B)**2*v*v,
   (A*A+B*B)*(u*u+v*v)-4*A*B*u*v,
   (A*A+2*B*B)*(u*u+v*v)+2*A*B*(u*u-v*v-2*u*v)]
x=A*(v*v-u*u)/(B*f[0])
y=2*A*u*v/(B*f[0])
assert cancel(x*x+y*y-A*A/(B*B))==0
for k,(r,s) in enumerate([(1,0),(0,1),(1,1)],1):
    assert cancel((x-r)**2+(y-s)**2-f[k]/(B*B*f[0]))==0
print("Distance parametrization verified.")
for i,k in combinations(range(4),2):
    print(i,k,factor(resultant(f[i].subs(v,1),f[k].subs(v,1),u)))
for z in f: print(factor(discriminant(z.subs(v,1),u)))
for s in [sqrt(2),-sqrt(2)]:
    C=4+2*s
    assert expand(C*f[3].subs({A:s,B:1})-(C*u-2*s*v)**2)==0
    assert cancel((1+(2*s/C)**2)*C-8)==0
for s in [-1,1]:
    assert expand(f[2].subs({A:s,B:1})-2*(u-s*v)**2)==0
    assert expand(f[1].subs({A:s,B:1})-4*(u if s==1 else v)**2)==0
assert expand((m+n*sqrt(2))**2-(2+sqrt(2))*n**2-m*m+n*(n-2*m)*sqrt(2))==0
assert expand((n-m)**2-m*m-n*(n-2*m))==0
assert expand(2*m*m-(n-m)**2-m*m+n*(n-2*m))==0
m=2*b*b*w*w-1
h=(1+j*w)**2-8*w*w
print("Resultant in w:", factor(resultant(m,h,w)))
assert expand(m+h).subs(w,0)==0
assert 1600+1-34*40>128
assert 1600+1-10*40>80
print("Double-root classes, norm identities and point-count thresholds verified.")
