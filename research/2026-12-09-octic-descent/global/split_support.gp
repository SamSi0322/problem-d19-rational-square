must(t,m)=if(!t,error(m));
{
A=x^2-2*x-1; B=x^2+2*x-1; D=-A-B; N=-A*B;
C=-D*(D-A); F=ellinit([-N^2,0]);
Q=[B*D,B^2*y]; P=[(x^2+1)^2,4*x*(x^2-1)*(x^2+1)];
must(ellisoncurve(F,P),"marked section");
must((B^2)^2*C==(B*D)^3-N^2*B*D,"second section");
must(poldegree(gcd(C,deriv(C)))==0 && poldegree(gcd(A*B,C))==0,"branch supports");
must(subst(C,x,1)==0 && subst(deriv(C),x,1)==8,"local derivative");
E=ellinit([-13,-18]); G=[17/4,15/8]; must(ellisoncurve(E,G) && ellorder(E,G)==0,"rank witness");
must((2*y-1)^3-13*(2*y-1)-18==simplify(y^4*subst(C,x,1+1/y)),"birational map");
print("C: y^2=x^3-13x-18; non-torsion point (17/4,15/8); origin corresponds to s=1.");
print("Marked and second sections verified; N has eight geometric simple zeros on C.");
bad=0;forprime(q=3,1000,for(a=0,q-1,aa=Mod(subst(A,x,a),q);bb=Mod(subst(B,x,a),q);cc=Mod(subst(C,x,a),q);if((aa*bb)==0 && issquare(cc) && q%8!=1,bad++)));
must(bad==0,"split support");
print("Independent residue check through 1000: all kernel-support primes 1 mod 8.");
s=29/21; w=120/441; aa=subst(A,x,s);bb=subst(B,x,s); nn=-aa*bb; dd=-aa-bb;
must(w^2==subst(C,x,s),"explicit parameter");
h=1;
n=core(numerator(nn)*denominator(nn));must(issquare(nn/n,&h),"scaling");
E=ellinit([-n^2,0]); qxy=[bb*dd/h^2,bb^2*w/h^3];pu=(s^2-1)/h;pv=2*s/h;pr=(s^2+1)/h;pxy=[pr^2,2*pr*pu*pv];
must(ellisoncurve(E,qxy)&&ellisoncurve(E,pxy),"specialization");
cls=core(numerator(qxy[1])*denominator(qxy[1]));must(!setsearch(Set([-n,-1,1,n]),cls),"descent support");
must(ellrank(E)[1..2]==[4,4],"example rank");
print("s=29/21: exact rank [4,4]; n=",n,", factors=",Vec(factor(n)[,1]),", x(Q) squareclass=",cls,", marked legs=",pu,",",pv,".");
}
quit
