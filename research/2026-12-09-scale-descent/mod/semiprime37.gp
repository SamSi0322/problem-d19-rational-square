require(ok,msg)={if(!ok,error(msg))};
{
p=89; q=1609; n=p*q;
require(isprime(p) && isprime(q) && n==143201,"primes");
for(i=1,2,
 u=[p,q][i];
 require(u%16==9 && kronecker(u,5)==1 && kronecker(u,37)==-1,"characters");
 r=sqrt(Mod(-1,u));
 require(kronecker(lift(1+r),u)==-1 && kronecker(lift(1-r),u)==-1,"both quartic characters");
);
require(kronecker(p,q)==-1 && kronecker(q,p)==-1,"edge");
require(kronecker(p,13)==-1 && kronecker(q,13)==1,"13-profile");
E=ellinit([-n^2,0]);
P=[-42849,28284480];
Q=[202557104046517689121/691572233613121,2514790856508664771390610009040/18186801313794022522081];
require(ellisoncurve(E,P) && ellisoncurve(E,Q) && ellorder(E,P)==0 && ellorder(E,Q)==0,"witnesses");
require(ellrank(E,2)[1..2]==[2,2],"unconditional rank bounds");
roots=[14232255761,7194555880,12279880689]/26297761;
require(apply(x->x^2,roots)==[Q[1],(Q[1]-n)/2,(Q[1]+n)/2],"marked rational square roots");
print("n=",n,", p=",p,", q=",q,", signs 5=(+,+), 13=(-,+), 37=(-,-)");
print("quartic characters (-,-); (p/q)=-1; algebraic rank bounds [2,2]");
print("marked rational square roots ",roots);
olds=[p,q];
for(i=1,3,r=[4289,4801,19249][i];
 require(isprime(r) && r%16==1 && Mod(2,r)^((r-1)/4)==1,"trivial quartic character");
 vs=concat([5,13,37],olds);for(j=1,#vs,require(kronecker(r,vs[j])==1,"paired residue"));olds=concat(olds,[r]));
print("Successive isolated primes ",olds[3..5]," preserve the obstruction.");
}
quit
