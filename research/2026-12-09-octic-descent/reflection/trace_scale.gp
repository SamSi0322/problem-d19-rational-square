\\ Symmetric scale identities over function fields and a full exact orbit.
must(ok,msg)=if(!ok,error(msg));
base(z)=z*(1-z)/(1+z);
disc(z)=z^2-6*z+1;
anti(z)=(z^2+2*z-1)/(z+1);
prodsc(a,b)=(a*b-1)*(a+b)/((a+1)*(b+1));
must(-4*prodsc(x,y)==(1+base(x))*(1+base(y))-anti(x)*anti(y),"symmetric formula");
absc=y*(1+x)/(1+y);
must((absc-1)*(absc-base(y))/absc==prodsc(x,y),"Legendre quotient");
tr=(y+1)/(y-1);
must(base(tr)==1/base(y) && anti(tr)==-anti(y)/base(y),"signed translate");
D4(z)=disc(z^2);
q4(a,b,s)=2*s^4-(1+a^2)*(1+b^2)*s^2+a^2*(1-b^2)^2+b^2*(1-a^2)^2;
must((4*z^2-(1+x^2)*(1+y^2))^2-D4(x)*D4(y)==8*q4(x,y,z),"quartic radical");
must(q4(x,x,z)==(z^2-2*x^2)*(2*z^2-(1-x^2)^2),"diagonal");
print("Trace scale, torsion sign swap, quartic and diagonal verified symbolically");
ii=Mod(z,z^2+1); En=ellinit([-161^2,0]);
iconj(P)=apply(c->subst(lift(c),z,-ii),P);
cm(P)=[-P[1],ii*P[2]];
qsqrt(u)={my(j);must(issquare(u,&j),"positive rational square");abs(j)};
marked(U)={my(X=polcoef(lift(U[1]),0,z));[qsqrt(X),qsqrt((X-161)/2),qsqrt((X+161)/2)]};
scale(W)={my(t=W[1]/161);polcoef(lift((t-ii)*subst(lift(t-ii),z,-ii)/2),0,z)};
sqclass(u)=core(numerator(u)*denominator(u));
{
my(B=[529*ii,8993*(ii-1)],V=[-63,1176],W=elladd(En,elladd(En,B,V),cm(V)));
my(T0=[0,0],Tp=[161,0],Tm=[-161,0],M=elladd(En,W,iconj(W)),N=cm(ellsub(En,W,iconj(W))));
my(U=marked(M),Uprime=marked(N),A=U[1],Bprime=Uprime[1],h=U[2],j=Uprime[2],k=U[3],l=Uprime[3]);
my(pred=vector(2,i,(A*Bprime+(-1)^i*161)/((A+k)*(Bprime+l))),a=h/(A+k),b=j/(Bprime+l));
my(values=apply(P->scale(elladd(En,W,P)),[[0],T0,Tp,Tm]),classes=apply(sqclass,values));
must(classes[1]==29 && classes[1]==classes[2] && classes[3]==classes[4] && classes[1]!=classes[3],"torsion orbit");
must(Set(classes)==Set(apply(sqclass,pred)),"independent traced squareclass prediction");
my(ds=qsqrt(D4(a)*D4(b)),rhs=vector(2,i,((1+a^2)*(1+b^2)+(-1)^i*ds)/4));
must(Set(apply(sqclass,rhs))==Set(classes),"quartic squareclasses");
print("n=161 mixed pair ",[a,b]," signed classes [-,+]=",apply(sqclass,pred));
print("Actual four scales ",values,"; squareclasses ",classes);
}
quit
