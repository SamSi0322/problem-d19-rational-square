"""Check the polynomial and finite group identities in the bearing argument."""
from sympy import I, symbols, expand, conjugate, primerange
X,Y,L=symbols("X Y L", real=True)
U=[X+I*Y-L*c for c in (0,1,I,1+I)]
C=X*X+Y*Y-L*(X+Y)
for j in range(4):
    opposite=3-j
    assert expand(U[j]*conjugate(U[opposite])+conjugate(U[j])*U[opposite]-2*C)==0
    horizontal=1 if j%2==0 else -1
    vertical=1 if j<2 else -1
    assert expand(U[j]*conjugate(U[j])-C-L*(horizontal*U[j].as_real_imag()[0]+vertical*U[j].as_real_imag()[1]))==0
assert expand(U[0]*conjugate(U[1])-C-L*Y*(1-I))==0
for a,b,T in [(0,1,Y),(2,3,L-Y),(0,2,X),(1,3,L-X)]:
    assert expand(U[a]*conjugate(U[a])*U[b]*conjugate(U[b])-(C+L*T)**2-(L*T)**2)==0
for p in primerange(3,20000):
    if p%8 in (1,7):
        order=p-(1 if p%4==1 else -1)
        assert order%8==0
        assert (-1)**(order//8)==(1 if p%16 in (1,15) else -1)
print("Verified four opposite dot products, four corner identities and four edge norms.")
print("Norm-one group exponent and conductor-16 character agree at split-2 primes below 20000.")
