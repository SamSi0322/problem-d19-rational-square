"""Polynomial identities and the smooth specialization used to test the generic section."""
from fractions import Fraction
from sympy import cancel, symbols

v,j,c=symbols('v j c')
def check(a,b):
    assert cancel(a-b)==0

cc=2*v/(1+v**2)
jj=2*c**2/(1+c**2)
B=j**4+4*j**3-2*j*j+4*j+1
check(B,(j*j+2*j-1)**2+4*j*(2-j))
check(jj*(2-jj),(2*c/(1+c*c))**2)
check(1+jj.subs(c,cc),((v*v-1)**2+16*v**2)/((v*v+1)**2+4*v**2))
check((j*j+1)**2-(2*j)**2,(j*j-1)**2)
check((j*j+1)**2-(2*j)**2+2*(j*j+1)*(2*j),B)
vv=6
cv=Fraction(2*vv,1+vv*vv)
jv=2*cv*cv/(1+cv*cv)
a,b=jv.as_integer_ratio()
m,l=a*a+b*b,2*a*b
z=Fraction(m*m-l*l,m*l)
p=11
P,Q=z.as_integer_ratio()
assert 2*P*Q*(P*P-4*Q*Q)%p
Z=P*pow(Q,-1,p)%p
k=2*pow(Z,-1,p)%p
sq={i*i%p for i in range(p)}
assert {(1+k)%p,(1-k)%p} - sq
for t in range(1,p):
    h=1-(1-k*k)*pow(t,-1,p)
    assert {(1+t+k)%p,(1+t-k)%p,(h+k)%p,(h-k)%p}-sq
print("Both primitive sums of squares and mark identities verified symbolically.")
print("v=6, j=",jv,", z=",z,", z mod 11=",Z,sep="")
print("Smooth projective genus-nine fibre has no F_11 point, including at base 0 and infinity.")
