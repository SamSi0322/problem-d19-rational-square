"""Check the symbolic descent identities and the five-label incidence matrix."""
from sympy import I, eye, ones, prod, symbols, simplify, expand

x,y,T,F=symbols("x y T F")
z,w=x+I*y,x-I*y
corners=[(0,0),(1,0),(1,1),(0,1)]
for omitted in range(5):
    selected=[corner for j,corner in enumerate(corners) if j != omitted]
    f=prod(z-a-I*b for a,b in selected)
    fb=prod(w-a+I*b for a,b in selected)
    norm=prod((x-a)**2+(y-b)**2 for a,b in selected)
    assert expand(f*fb-norm)==0
    # Substitute the universal relation fbar = T^2/f.
    assert simplify((2*T+F+T*T/F)/F-(1+T/F)**2)==0
    assert simplify((2*T-F-T*T/F)/F+(1-T/F)**2)==0
    print("omitted",omitted,"finite factors",len(selected),"pole branches",len(selected)%2)
M=ones(5)-eye(5)
assert M.det()==4 and M.inv()==ones(5)/4-eye(5)
print("five omission matrix determinant 4; inverse J/4-I")
