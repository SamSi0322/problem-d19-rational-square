"""Exact identities and discriminants in the all-quadratic-extension obstruction."""
import sympy as s
x,t,Y=s.symbols("x t Y")
g=[x,-t/x,(t-x)/(x+1),t*(x+1)/(x-t)]
h=[x,-t/x,t*(1-x)/(x+t),(x+t)/(x-1)]
classes=[-t,t+1,t*(t+1)]
F=x*(x+1)*(x-t)
Fr=(x/t)*(x/t+1)*(x/t-1/t)
assert s.cancel(t**4*F*Fr/x**2-t*(x*x-1)*(x*x-t*t))==0
X=t*(1-t*t)*(x-1)/(x+1)
Y2=(2*t*(1-t*t)/(x+1)**2)**2*t*(x*x-1)*(x*x-t*t)
assert s.cancel(Y2-X*(X+t*(t-1)**2)*(X+t*(t+1)**2))==0
for i,f in enumerate(g):
    row=[]
    for j,l in enumerate(h):
        eq=s.factor(s.together(f-l).as_numer_denom()[0])
        if eq==0:
            assert i==j and i<2
            row.append("equal")
            continue
        assert s.degree(eq,x)==2
        d=s.discriminant(eq,x)
        found=[]
        for k,c in enumerate(classes):
            fac=s.factor(s.cancel(d/c))
            n,fs=s.factor_list(fac.as_numer_denom()[0])
            m,gs=s.factor_list(fac.as_numer_denom()[1])
            if s.sqrt(n/m).is_rational and all(e%2==0 for _,e in fs+gs):
                found.append(k)
        assert len(found)==1
        row.append(str(classes[found[0]]))
    print(" | ".join(row))
print("PASS product curve, its Weierstrass model, and 14 exceptional discriminants")
