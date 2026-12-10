"""Exact symbolic identities and finite-field traces for the Brauer calculations."""
from sympy import I, Poly, Rational, expand, symbols, together

def elliptic_trace(p, a2, a4):
    return -sum(0 if v == 0 else 1 if pow(v, (p-1)//2, p) == 1 else -1
                for x in range(p) for v in [(x**3+a2*x*x+a4*x) % p])

def main():
    x,y,z,n,v=symbols("x y z n v")
    c=1+I
    P=z*(z-1)*(z-I)*(z-1-I)
    t=I*z/(z-1-I)
    assert together((t**3-t)*(z-1-I)**4-(1-I)**2*P).expand().simplify()==0
    xx=n*I+c*v**2
    U=2+2*n*I/(c*v**2)
    assert together(4*(xx**3-n**2*xx)/(c**2*v**6)-c*(U**3-2*U**2+2*U)).expand().simplify()==0
    nn=50161
    kx=Rational(36067977370225,8714304)
    ky=Rational(-216596176782942484745,25724625408)
    u=(y+ky)/(x-kx)
    u0=ky/(nn-kx)
    f=(2952*u-5969159)**2-nn*162**2
    g=2952-5969159*(u-u0)/(x-nn)
    numerator=together(f-(x-nn)*g**2).as_numer_denom()[0]
    assert Poly(numerator,y).rem(Poly(y*y-x**3+nn*nn*x,y)).is_zero
    print("Verified Gaussian product, genus-two Prym quotient, and F1=(x-50161)g^2.")
    for p in (5,13):
        cm=elliptic_trace(p,0,-1)
        nc=elliptic_trace(p,2,2)
        assert (4*p-cm**2,2*nc**2)==(16,8)
        print(f"p={p}, traces E1,E128={cm},{nc}, p^5 det(1-F | T(1))={16*8**4}")
    assert elliptic_trace(3,2,2)==2
    # Label one point at infinity by a four-bit sign word modulo 1111.
    def sheet(word):
        return min(word,word ^ 15)
    def node(u0,v0):
        shifts=[j for j in range(16) if j.bit_count()%2 == 0]
        return min((sheet(u0^j),sheet(v0^j)) for j in shifts)
    nodes={node(u0,v0) for u0 in range(8) for v0 in range(8)}
    assert len(nodes)==16
    for conjugate in (False,True):
        for twist in (False,True):
            fixed=0
            for u0,v0 in nodes:
                un,vn=(v0,u0) if conjugate else (u0,v0)
                if twist:
                    un,vn=un^1,vn^1
                fixed+=node(un,vn)==(u0,v0)
            sign_i=(-1)**conjugate
            sign_n=(-1)**twist
            assert fixed==8+4*sign_n+4*sign_i*sign_n
    print("Verified 16 infinity nodes and their character 8+4 chi_n+4 chi_-n.")
    # The rational annihilating polynomial at p=5, scaled to be integral at 2.
    T=symbols("T")
    m=(T+1)*(5*T**2+6*T+5)*(5*T**2-6*T+5)
    assert m.subs(T,1)==128
    assert (5*T**2+6*T+5).subs(T,1)==16
    assert ((T+1)*(5*T**2-6*T+5)).subs(T,1)==8
    print("p=5 annihilators at 1: product 128, positive block 16, negative block 8.")

if __name__=="__main__":
    main()
