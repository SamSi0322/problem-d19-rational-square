"""Exact reciprocal-radius identities and sample finite-level bijections."""
from sympy import symbols, cancel, diff
w=symbols("w")
F=w*(161*w-2)/(1-288*w*w)
f=w*(322*w-1)/(1-4608*w*w)
assert cancel(F.subs(w,4*w)/8-f)==0
assert diff(F,w).subs(w,0)==-2
print("Dyadic rescaling and odd-prime derivative verified.")
for p,e in [(2,14),(3,9),(5,6),(7,5),(23,3),(127,2)]:
    q=p**e
    if p==2:
        values={u*(322*u-1)*pow(1-4608*u*u,-1,q)%q for u in range(q)}
        assert len(values)==q
    else:
        values={u*(161*u-2)*pow(1-288*u*u,-1,q)%q for u in range(0,q,p)}
        assert values==set(range(0,q,p))
    print("Bijection verified modulo",q)
