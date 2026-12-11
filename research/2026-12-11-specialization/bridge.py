"""Exact calculations for the passage between the physical and auxiliary pencils."""
import sympy as s
x,y,p,q,a,b,u,k=s.symbols('x y p q a b u k')
A=x*x+y*y
B=(x-1)**2+y*y
C=x*x+(y-1)**2
D=(x-1)**2+(y-1)**2
S=(A+D)/2
def check(*args):
    for f in args: assert s.cancel(f)==0
def reduce_pq(f):
    return s.rem(s.rem(s.expand(f),p*p-A*D,p),q*q-B*C,q)
check(S**2-A*D-(x+y-1)**2,B*C-(1-S)**2-(x+y-1)**2,
      S**2-B*C-(x-y)**2,A*D-(1-S)**2-(x-y)**2)
U=2*S-1+p-q
check(reduce_pq((p+q)*(p-q)+(2*x-1)*(2*y-1)),
      reduce_pq(((p+q)**2-1)*((p-q)**2-1)+4*(x-y)**2*(x+y-1)**2),
      reduce_pq(U*(2*S-1-p+q)-(p+q)**2+1),
      reduce_pq(U*(q-1+S)+(S+p)*(1-p-q)))
t=(1+k)/(1-k)
r=(1+t)/2
xi=u/(1-k)
f=[(xi+1)/r,(xi+t)/r,t*(xi-1)/(r*xi),(xi-t)/(r*xi)]
roots=s.symbols('C P B M')
cc,pp,bb,mm=roots
rr=[(pp-mm)/2,(bb-cc)/2,(bb+cc)/2,(pp+mm)/2]
xx=(1-rr[1]**2+rr[0]**2)/2
yy=(1-rr[2]**2+rr[0]**2)/2
def red(f0):
    for i,z in enumerate(roots):
        f0=s.rem(s.expand(f0),z*z-s.cancel(f[i]),z)
    check(f0)
red(rr[0]*rr[3]+rr[1]*rr[2]-k)
for i,rr0 in enumerate(rr):
    red((xx-i%2)**2+(yy-i//2)**2-rr0**2)
print('Signed products, inverse map and transfer of the fifth square verified.')
m=(a*a+b*b)/2
l=(a*a-b*b)/2
z=(m*m-l*l)/(m*l)
check(z-4*a**2*b**2/(a**4-b**4),z*z+4-((m*m+l*l)/(m*l))**2)
for v in [(z+2)/(z-2),(z-2)/(z+2)]:
    d=v*(1+v)
    check(v*v-d+v,v*v-d*(1+v)/2+v*(1+v*v)/2)
for i in range(1,64,2):
    for j in range(1,64,2):
        if i%8==3 and j%8==7:
            a0,b0=(i+j)//2,(i-j)//2
            assert a0%2 and b0%4==2 and (2*a0*b0)%8==4
print('Auxiliary dense family and reciprocal elliptic classes verified.')
