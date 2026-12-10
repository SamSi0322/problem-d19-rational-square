n=50161; E=ellinit([-n^2,0]);
P=[727758529/14161,4270884257520/1685159];
Q=[1646270877797503/6553388209,65451054046957156597368/530516435683177];
good=[5,7,11,23,61,157,313];
sfree(q)=core(numerator(q)*denominator(q));
redpt(V,p)=if(denominator(V[1])%p==0,[0],apply(z->Mod(z,p),V));
must(ok,msg)=if(!ok,error(msg));
{
must(ellisoncurve(E,P)&&ellisoncurve(E,Q)&&ellrank(E)[1..2]==[2,2],"algebraic rank or inputs");
must(ellcard(ellinit(E,3))==4&&ellcard(ellinit(E,5))==8,"torsion upper bound");
Kum=apply(V->apply(sfree,[V[1],V[1]-n]),[P,Q]);
tors=Set([[1,1],[-1,-n],[n,2],[-n,-2*n]]);
for(mask=1,3,cl=vector(2,k,sfree(if(mask%2,Kum[1][k],1)*if(mask>=2,Kum[2][k],1)));must(!setsearch(tors,cl),"2-saturation"));
print("algebraic rank 2; E(Q)_tors=E[2]; Kummer coordinates on P,Q: ",Kum);
card=apply(p->ellcard(ellinit(E,p)),good);
L=lcm(card);others=Set(concat([3,5,7,11,13],Vec(factor(L)[,1])));
print("seven group orders ",card," lcm=",L," prime factors ",Vec(factor(L)[,1]));
for(j=1,#others,l=others[j];if(l==2,next);
 sol=vector(l+1,k,0);
 forprime(p=3,12000,if(p==l || n%p==0,next);C=ellinit(E,p);N=ellcard(C);if(N%l,next);
 A=ellmul(C,redpt(P,p),N/l);B0=ellmul(C,redpt(Q,p),N/l);
 for(k=0,l,if(sol[k+1],next);V=if(k==l,B0,elladd(C,A,ellmul(C,B0,k)));if(#V==2,sol[k+1]=p));
 if(vecmin(sol)>0,break));
 must(vecmin(sol)>0,"missing finite-field saturation witness");
 print("l=",l," witnesses for [1:0],...,[1:l-1],[0:1]: ",sol)
);
hP=max(abs(numerator(P[1]/n)),denominator(P[1]/n));
hQ=max(abs(numerator(Q[1]/n)),denominator(Q[1]/n));
must(hP<(8/3)^21 && hQ<(8/3)^31 && (11/4)^10<n && (8/3)^3>16,"rational bounds for height comparison");
must(22*32<16^2*3,"rank-two index bound");
print("height numerators H(x(P)/n)=",hP,", H(x(Q)/n)=",hQ,"; rank-two height bound gives index < 16");
}
quit
