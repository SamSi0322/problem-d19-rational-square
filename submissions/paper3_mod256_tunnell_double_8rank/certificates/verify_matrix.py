"""Independently compare EVERY entry for samples of corank two and three.
Uses certified PARI class groups, independently recovered genus characters,
and explicit quadratic/quartic symbols in the completely split Legendre case.
"""
from ast import literal_eval
from math import prod,isqrt
from verify_redei import gp,products,ker


def bit(x,p): return int(pow(x%p,(p-1)//2,p)!=1)
def root_of_two(p): return next(r for r in range(p) if r*r%p==2)
def expected(p,q):  # [2,q,p]
    if p==q: return int(pow(2,(p-1)//4,p)!=1)
    b=0
    while isqrt(q+2*b*b)**2!=q+2*b*b: b+=1
    a=isqrt(q+2*b*b)
    return bit(a+b*root_of_two(p),p)
def entries(P,data):
    cyclic,jideals,gens=data
    even=[i for i,g in enumerate(cyclic) if not g%2]
    result=[]
    for d in P:
        opts=[s for s in range(1<<len(even)) if all(
            (sum((s>>k&1)*coords[i] for k,i in enumerate(even)) % 2)==bit(d,p)
            for p,coords in gens)]
        assert len(opts)==1,(P,opts)
        chi={i:opts[0]>>k&1 for k,i in enumerate(even)}
        assert all(cyclic[i]%4==0 or not chi[i] for i in even)
        row=[]
        for coords in jideals:
            e=sum(chi[i]*coords[i] for i in even)
            assert not e%2
            row.append((e//2)%2)
        result.append(row)
    return result
def main():
    fam=[]
    for t,bound in ((2,100000),(3,50000000)):
        choices=(P for P in products(bound,t,1500) if all(p%8==1 for p in P) and len(ker(P))==1<<t)
        for i,P in enumerate(choices):
            if i==20: break
            fam.append(P)
    pre='f(s,V)={my(B=bnfinit(x^2+s),T=List(),U=List(),l);if(!bnfcertify(B),error("uncertified"));for(i=1,#V,listput(T,Vec(bnfisprincipal(B,idealprimedec(B,V[i])[1],0))));forprime(l=3,257,if(kronecker(-s,l)==1,listput(U,[l,Vec(bnfisprincipal(B,idealprimedec(B,l)[1],0))])));return([B.cyc,Vec(T),Vec(U)])};'
    cmd=[pre]
    for P in fam:
        n=prod(P); v=[2]+list(P[:-1])
        cmd.extend(f'print(f({s},{v}))' for s in (n,2*n))
    lines=gp(cmd)
    for i,P in enumerate(fam):
        a=entries(P,literal_eval(lines[2*i])); b=entries(P,literal_eval(lines[2*i+1]))
        delta=[[x^y for x,y in zip(r,s)] for r,s in zip(a,b)]
        correct=[[(q-1)//8%2]+[expected(p,q) for p in P[:-1]] for q in P]
        assert delta==correct,(P,a,b,correct)
    print('All matrix entries passed:',len(fam),'examples;',sum(len(P)**2 for P in fam),'entries;',[(t,sum(len(P)==t for P in fam)) for t in (2,3)])
if __name__=='__main__': main()
