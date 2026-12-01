"""Generate PARI/GP exact tests of quadratic, quartic or sextic tensors at all necessary divisors.
Usage: python3 check_sextic_charts.py PATH/sections_integer.txt | gp -q -f
Use quartics_integer.txt for both quartic tensors, or --quadratic for the corrected quadratic.
The nonnumeric residue parameter h is transcendental. No interpolation.
"""
import sys
from pathlib import Path
from collections import defaultdict
def section_file(path):
    data=[]
    for line in Path(path).read_text().splitlines():
        if line=="section":data.append(defaultdict(list));continue
        c,j,k,a=map(int,line.split())
        data[-1][c].append(f"({a})*u^{j}*v^{k}")
    assert len(data) in (2,7)
    return data
print('default(parisizemax,4000000000); default(parisize,200000000);')
print('u;v;t;h;b; ii=Mod(b,b^2+1);')
print('qs(x)=x*(x^2-1/4);')
if sys.argv[1]=='--quadratic':
    print('fg=u^6+3*u^4*v^2+3*u^2*v^4+4*u^2*v^2+u^2/4+v^6+v^2/4;')
    print('f2=u^6+3*u^4*v^2-3*u^4/2+3*u^2*v^4+3*u^2*v^2-3*u^2/4+v^6+v^4/2+v^2/4-1/8; f0=substvec(f2,[u,v],[v,u]);')
    print('polys=[[2*u^2*v*f2,-4*fg,2*u*v^2*f0]];')
    order=2
else:
    pieces=section_file(sys.argv[1])
    order=max(c for piece in pieces for c in piece)
    assert order in (4,6)
    for j,data in enumerate(pieces,1):
        for c in range(order+1):
            print(f'f{j}c{c}='+('+'.join(data[c]) or '0')+';')
    print('polys=['+','.join('['+','.join(f'f{j}c{c}' for c in range(order+1))+']' for j in range(1,len(pieces)+1))+'];')
print(f'nn={order+1}; hh={order//2};')
print('''{check(U,V,id)=
my(D=(qs(U)*qs(V)*prod(e=0,1,prod(f=0,1,(U+(-1)^e/2)^2+(V+(-1)^f/2)^2)))^hh);
my(need=valuation(D,t), xx=vector(nn,c,floor(c/2)), yy=Vecrev(xx),
    ut=deriv(U,t),vt=deriv(V,t),uh=deriv(U,h),vh=deriv(V,h));
my(C=matrix(nn,nn,c,j,qs(U)^xx[c]*qs(V)^yy[c]*sum(a=max(0,j-c),min(j-1,nn-c),
 binomial(nn-c,a)*ut^(nn-c-a)*uh^a*binomial(c-1,j-1-a)*vt^(c-j+a)*vh^(j-1-a))));
for(s=1,#polys,my(ev=vector(nn,c,subst(subst(polys[s][c],u,U),v,V)));
 for(j=1,nn,my(N=sum(c=1,nn,ev[c]*C[c,j]));
    if(N!=0&&valuation(N,t)<need,error(Str("pole ",id," section ",s," component ",j))));
);print("PASS ",id,"  ",#polys," tensors of order ",nn-1);}''')
charts=[
 ('isotropic','-1/2+ii*(h+1/2)+t^2','h'),('four-corner','-1/2+t','-1/2+h*t'),
 ('generic infinity','1/t','h/t'),('circular infinity','1/t^2','ii/t^2+h'),
 ('generic edge','-1/2+t^2','h'),('edge/isotropic','-1/2+t^2','-1/2+ii+h*t^2'),
 ('generic mid','t^2','h'),('mid center','t','h*t'),('edge/mid','-1/2+t^2','h^2*t^2'),
 ('triple isotropic/mid','t^2/2','-1/2+ii/2+h*t^2'),('axial infinity I','h','1/t^2'),
 ('axial infinity II','t','1/(h*t)'),('axial edge crossing','-1/2+t^2','1/(h^2*t^2)')]
for name,u,v in charts:print(f'check({u},{v},"{name}");')
print('quit')
