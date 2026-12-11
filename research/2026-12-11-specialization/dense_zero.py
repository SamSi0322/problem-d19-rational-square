"""Exact witnesses for optional avoidance of any finite set of primes >=5."""
def primes(limit):
    for p in range(2,limit+1):
        if all(p%d for d in range(2,p) if d*d<=p):
            yield p

def values(t,u):
    a,b=1-288*t*t,t*(161*t-2)
    f=u*u+1
    return a,b,(f,(a+b)**2*u*u+(a-b)**2,(a*a+b*b)*f-4*a*b*u,
                 (a*a+2*b*b)*f+2*a*b*(u*u-1-2*u))

def residue(p,z):
    assert z!=0
    j=0
    while z%p==0:
        j+=1
        z//=p
    return j,z%p

for p,t,u in ((5,3,35),(7,2,6)):
    a,b,f=values(t,u)
    assert a*b%p
    witness=[residue(p,z) for z in f]
    assert all(j in (0,2) and pow(z,(p-1)//2,p)==1 for j,z in witness)
    print(p,t,u,witness)

tested=0
print("p t u (v=1)")
for p in primes(1600):
    if p<=7:
        continue
    squares={i*i%p for i in range(1,p)}
    for t in range(1,p):
        for u in range(p):
            a,b,f=values(t,u)
            if a*b%p and all(z%p in squares for z in f):
                print(p,t,u)
                break
        else:
            continue
        break
    else:
        raise AssertionError(p)
    tested+=1
print("All",tested,"primes between 11 and 1600 passed.")
