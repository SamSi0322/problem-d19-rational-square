"""Generate a PARI/GP rational resultant test; pipe stdout to gp -q -f."""
from pathlib import Path
from collections import defaultdict

sections=[]
for line in Path(__file__).with_name('quartics_integer.txt').read_text().splitlines():
    if line=='section':
        sections.append(defaultdict(list))
        continue
    c,j,k,a=map(int,line.split())
    sections[-1][c].append(f'({a})*u^{j}*v^{k}')
assert len(sections)==2
print('default(parisizemax,1500000000);default(parisize,120000000);t;u;v;')
print('q(x)=x*(x^2-1/4);')
print('P1=(u^2+v^2)^3+4*u^2*v^2+(u^2+v^2)/4;')
print('trans(x,y)=(x^2+y^2)^3-3*x^4/2+3*x^2*y^2-3*x^2/4+y^4/2+y^2/4-1/8;')
print('W2=2*u*v*trans(u,v)*(v^2-1/4)-4*P1*(u^2-1/4)*(v^2-1/4)*t+2*u*v*trans(v,u)*(u^2-1/4)*t^2;')
print('Qall=prod(e=0,1,prod(f=0,1,(u+(-1)^e/2)^2+(v+(-1)^f/2)^2));')
print('S6=u^2*v^2*(u^2+v^2)+3*(u^4+v^4)/4-u^2*v^2-(u^2+v^2)/16-1/32;')
print('E=q(u)^4*q(v)^4*(u^2-v^2)^4*Qall^4*(u^2+v^2-1/2)^2*S6^2;')
for j,data in enumerate(sections,1):
    coefficients=['('+('+'.join(data[c]) or '0')+')' for c in range(5)]
    x=[0,1,1,2,2]
    blocks=[f'{coefficient}*q(u)^{x[c]}*q(v)^{x[4-c]}*t^{c}' for c,coefficient in enumerate(coefficients)]
    print('W4='+('+'.join(blocks))+f'; W4_{j}=W4;')
    expected = [1048576,8305770496][j-1]
    print(f'R=polresultant(W2,W4,t); if(R!={expected}*E,error("unexpected factor")); k{j}=R/E; print("quartic {j}: R/E = ",k{j});')
print('eval3(F,x,y,z)=subst(subst(subst(F,u,x),v,y),t,z);')
print('OmegaSq=u^2*v^2*W2^2; ws=[W4_1,W4_2];')
print('m=matrix(2,2,i,j,eval3(ws[j],1,2,i)); rhs=vector(2,i,eval3(OmegaSq,1,2,i))~; cc=m^-1*rhs;')
print('if(cc[1]*ws[1]+cc[2]*ws[2]!=OmegaSq,error("square relation"));print("omega2 square coefficients = ",cc); quit')
