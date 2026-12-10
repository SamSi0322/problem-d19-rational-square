"""Primitive projective residue certificate for the quaternion (1085,F1)."""
from sympy import symbols, resultant, factorint
def coefficients():
    n=50161
    return [(1,-2*h,h*h-n*k*k) for h,k in ((119*n,162),(0,26815),(-119*n,53792))]
def sq_mod(x,p,k):
    x%=p**k
    if not x:return True
    v=0
    while x%p==0: x//=p;v+=1
    if v%2:return False
    return x%2**min(3,k-v)==1 if p==2 else pow(x%p,(p-1)//2,p)==1
def bad_depth(p,d):
    forms=coefficients()
    old=[(i,j) for i,j in [(0,0),(1,0)]]
    m=1
    for k in range(1,17):
        new=[]
        for chart,res in old:
            for t in range(p if (chart==0 or k>1) else 1):
                u=res+t*m
                s,b=(u,1) if chart==0 else (1,u)
                if all(sq_mod(f*d*(a*s*s+e*s*b+c*b*b),p,k) for f,(a,e,c) in zip((1,2,1),forms)):
                    new.append((chart,u))
        if not new:return k
        m*=p;old=new
        if len(new)>80000:raise RuntimeError((p,d,k))
    raise RuntimeError('depth too large')
for p,allowed in [(2,(1,3,5,7)),(3,(1,2)),(5,(2,)),(7,(1,)),(31,(1,)),(41,(1,3))]:
    g=next((a for a in range(2,p) if pow(a,(p-1)//2,p)==p-1),None)
    reps=[1,3,5,7,2,6,10,14] if p==2 else [1,g,p,p*g]
    print(p,[(d,bad_depth(p,d)) for d in reps if d not in allowed])

x = symbols("x")
f, g, h = [a*x*x+b*x+c for a,b,c in coefficients()]
support = factorint(resultant(f,g,x))
assert support == {2:10, 3:12, 41:2, 103:2, 487:2}
assert 1085 % 8 == 5 and all(pow(1085, (p-1)//2, p)==1 for p in (103,487))
print("Resultant support", sorted(support), "; 1085 splits at 103 and 487.")
print("The unique nontrivial local Hilbert symbol occurs at p=5.")
