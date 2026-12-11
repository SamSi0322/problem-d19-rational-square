"""Genus-four hyperelliptic enumeration via exact point counts. No imports beyond Python."""
from itertools import product

def trim(v):
    while v and not v[-1]:
        v.pop()
    return v

def remainder(f,g):
    f=trim(f[:])
    while len(f)>=len(g):
        k=f[-1]*g[-1]%3
        pos=len(f)-len(g)
        for j,x in enumerate(g):
            f[pos+j]=(f[pos+j]-k*x)%3
        trim(f)
    return f

def is_squarefree(f):
    a,b=f,trim([i*x%3 for i,x in enumerate(f) if i])
    while b:
        a,b=b,remainder(a,b)
    return len(a)==1

class Field:
    def __init__(self,poly):
        self.poly=poly
        self.m=len(poly)-1
        self.size=3**self.m
        self.digits=[[(x//3**i)%3 for i in range(self.m)] for x in range(self.size)]
        self.mul=[[self.multiply(x,y) for y in range(self.size)] for x in range(self.size)]
        assert all(len(set(row))==self.size for row in self.mul[1:])
        squares={self.mul[t][t] for t in range(1,self.size)}
        self.chi=[0 if x==0 else 1 if x in squares else -1 for x in range(self.size)]
        self.orbits=[]
        seen=set()
        for x in range(self.size):
            if x in seen:continue
            cycle=[]
            y=x
            while y not in seen:
                cycle.append(y)
                seen.add(y)
                y=self.mul[self.mul[y][y]][y]
            assert y==x
            self.orbits.append((self.mul[x],len(cycle)))

    def multiply(self,x,y):
        coeffs=[0]*(2*self.m-1)
        for i,a in enumerate(self.digits[x]):
            for j,b in enumerate(self.digits[y]):
                coeffs[i+j]+=a*b
        res=remainder([k%3 for k in coeffs],self.poly)
        return sum(t*3**i for i,t in enumerate(res))

    def trace(self,f):
        # Monic, even degree, so the projective model has two points at infinity.
        value=-1
        for table,n in self.orbits:
            y=1
            for a in reversed(f[:-1]):
                t=table[y]
                y=t-(t%3)+(t+a)%3
            value-=n*self.chi[y]
        return value

fields=[Field(p) for p in ([0,1],[1,0,1],[1,2,0,1],[2,1,0,0,1])]
total=possible=0
for coeffs in product(range(3),repeat=10):
    f=list(coeffs)+[1]
    if not f[0] or sum(f)%3==0 or sum((-1)**j*a for j,a in enumerate(f))%3==0:
        continue
    if not is_squarefree(f):
        continue
    total+=1
    p=[0]+[k.trace(f) for k in fields]
    e=[1]
    for n in range(1,5):
        numerator=-sum(e[n-i]*p[i] for i in range(1,n+1))
        assert numerator%n==0
        e.append(numerator//n)
    # Monic characteristic polynomial, descending. Apply functional equation.
    f=e+[e[i]*3**(4-i) for i in range(3,-1,-1)]
    for j in range(5):
        f[j+2]-=6*f[j]
        f[j+4]-=9*f[j]
    if not any(f[5:]):
        possible+=1
assert total==16587 and possible==0
print("All 16587 squarefree monic degree-ten polynomials without linear factors tested over F3.")
print("No Frobenius polynomial divisible by (X^2+3)^2.")
