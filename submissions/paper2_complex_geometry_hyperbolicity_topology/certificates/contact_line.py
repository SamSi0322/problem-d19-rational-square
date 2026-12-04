"""Emit a PARI/GP exact calculation on a projective test line over F_1009."""

from argparse import ArgumentParser
from pathlib import Path
from contact_certificate import read_blocks


def gp_rows(block, weight):
    # The arrays use mathematical exponents plus one for GP's indexing.
    terms = [[],[],[]]
    for j,l,k,c in block:
        a,b = (j+1)//2,(weight-j+1)//2
        fac = (c * 4**(weight//2+1-a-b)) % 1009
        for which,(cx,cy) in enumerate((('xx','yy'),('xd','yy'),('xx','yd'))):
            terms[which].append(f'{fac}*{cx}[{l+1},{a+1}]*{cy}[{k+1},{b+1}]*tt[{j+1}]')
    return ['+'.join(row) for row in terms]


if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('coefficients',type=Path,nargs='?',default=Path(__file__).parent)
    parser.add_argument('--slope',type=int,default=3)
    parser.add_argument('--intercept',type=int,default=7)
    args=parser.parse_args()
    print('default(parisize,60000000); default(parisizemax,2000000000); t; x; u; v;')
    print(f'p=1009; s=Mod(1,p); X=x*s; Y={args.slope}*X+{args.intercept};')
    print('q(u)=u*(u^2-1/4);\nQ(u)=4*q(u);\nqd(u)=12*u^2-1;')
    print('mval(u,l,a)=u^l*Q(u)^a;\nmder(u,l,a)=if(l,l*u^(l-1)*Q(u)^a,0)+if(a,a*u^l*Q(u)^(a-1)*qd(u),0);')
    print('xx=matrix(32,5,l,a,mval(X,l-1,a-1)); yy=matrix(32,5,l,a,mval(Y,l-1,a-1)); xd=matrix(32,5,l,a,mder(X,l-1,a-1)); yd=matrix(32,5,l,a,mder(Y,l-1,a-1)); tt=vector(7,j,t^(j-1));')
    print('contact(m,W,Wu,Wv)=[m*W-t*deriv(W,t),deriv(W,t),Wu+t*Wv];')
    print('trans(u,v)=(u^2+v^2)^3-3*u^4/2+3*u^2*v^2-3*u^2/4+v^4/2+v^2/4-1/8;')
    print('central(u,v)=(u^2+v^2)^3+4*u^2*v^2+(u^2+v^2)/4;')
    print('pol=128*u*v*(2*u*v*trans(u,v)*(v^2-1/4)-4*central(u,v)*(u^2-1/4)*(v^2-1/4)*t+2*u*v*trans(v,u)*(u^2-1/4)*t^2);')
    print('line(f)=subst(subst(f,u,X),v,Y);\nA=contact(2,line(pol),line(deriv(pol,u)),line(deriv(pol,v)));')
    blocks=[(4,read_blocks(args.coefficients/'quartics_integer.txt')[0])]+[(6,block) for block in read_blocks(args.coefficients/'sections_integer.txt')]
    for j,(weight,block) in enumerate(blocks):
        for label,expr in zip(('ww','wu','wv'),gp_rows(block,weight)):
            print(f'{label}={expr};')
        print(f'{"B" if j==0 else "C"+str(j)}=contact({weight},ww,wu,wv);')
    print('makeD(C)=matdet(Mat([A~,B~,C~]));\nDs=[makeD(C1),makeD(C2),makeD(C3),makeD(C4),makeD(C5),makeD(C6),makeD(C7)];')
    print('H=q(X)*q(Y)*prod(j=0,3,(X+(-1)^(j%2)/2)^2+(Y+(-1)^floor(j/2)/2)^2);')
    print('for(i=1,7,if(poldegree(Ds[i],t)!=11,error("binary degree loss"))); allR=List(); for(i=1,6, for(j=i+1,7, R=polresultant(Ds[i],Ds[j],t); qi=divrem(R,H^61); if(qi[2]!=0,error("denominator division")); listput(allR,qi[1]); ));')
    print('G=0;md=-1; for(k=1,#allR,G=gcd(G,allR[k]);md=max(md,poldegree(allR[k],x))); if(md<0,error("zero resultants")); inf=565-md; print("mixed group maximum degree = ",md,", gcd degree = ",poldegree(G,x),", homogeneous gcd = ",poldegree(G,x)+inf);')
    print('DD(U,V,W)=matdet(Mat([U~,V~,W~]));')
    print('rr(U,m,V,n)={if(U==0||V==0,return(0)); if(poldegree(U,t)!=m||poldegree(V,t)!=n,error("binary degree loss mixed")); my(r=polresultant(U,V,t),z=divrem(r,H^((m*n+1)/2))); if(z[2]!=0,error("mixed division")); z[1]};')
    print('Cs=[C1,C2,C3,C4,C5,C6,C7];')
    print('for(j=2,6, F=DD(A,Cs[1],Cs[j]); E=DD(B,Cs[j],Cs[j+1]); Z=rr(F,13,E,15); if(Z!=0,G=gcd(G,Z);inf=min(inf,4*(13*15+13+15)-7-poldegree(Z,x)))); print("after additional mixed triples degree = ", poldegree(G,x)+inf);')
    print('for(j=2,5, F=DD(Cs[1],Cs[j],Cs[j+1]); E=DD(Cs[j],Cs[j+1],Cs[j+2]); Z=rr(F,17,E,17); if(Z!=0,G=gcd(G,Z);inf=min(inf,4*(17*17+34)-7-poldegree(Z,x)))); print("final affine gcd degree = ",poldegree(G,x),", infinity multiplicity = ",inf,", homogeneous gcd degree = ",poldegree(G,x)+inf); print("gcd factors = ",lift(factor(G))); quit;')
