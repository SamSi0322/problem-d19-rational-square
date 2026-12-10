ii=Mod(z,z^2+1); n=50161; E=ellinit([-n^2,0]); a=29767; b=23863;
P=[727758529/14161,4270884257520/1685159];
Q=[1646270877797503/6553388209,65451054046957156597368/530516435683177];
s=sqrtint((a^2+b^2)/2);m=sqrtint(a*b/n);
B=[n*ii*a/b,n^2*(1-ii)*s*m/b^2];
cm(V)=[-V[1],ii*V[2]];
L=[2,3,5,7,11,13,17,37,41,103,487];
lsq(f,p)={my(v=valuation(f,p),u=f/p^v);return(v%2==0 && if(p==2,lift(Mod(u,8))==1,kronecker(lift(Mod(u,p)),p)==1))};
required(ok,msg)=if(!ok,error(msg));
{
required(s^2==(a^2+b^2)/2 && m^2==a*b/n,"seed parameters");
for(j=1,3,required(ellisoncurve(E,[B,P,Q][j]),"elliptic input"));
W=elladd(E,B,elladd(E,ellmul(E,elladd(E,P,Q),-3),cm(elladd(E,P,ellmul(E,Q,3)))));
required(ellisoncurve(E,W),"elliptic result");
t=W[1]/n; f=norm(t-ii)/2;
required(f!=0 && issquare(norm(t)) && issquare(norm(t+1)/2) && issquare(norm(t-1)/2),"ratio tests");
print("n=50161, W=B-3P-3Q+[i](P+3Q)");
for(j=1,#L,p=L[j]; v=valuation(f,p); u=f/p^v;
 required(lsq(f,p),"unexpected local obstruction");
 print("p=",p," valuation=",v," unit residue=",lift(Mod(u,if(p==2,8,p)))));
bad=0;forprime(p=2,200,if(!lsq(f,p),bad=p;break));
required(bad>0 && !issquare(f),"expected a global obstruction");
print("first obstructing prime=",bad,"; valuation=",valuation(f,bad),"; unit residue=",lift(Mod(f/bad^valuation(f,bad),bad)));
}
quit
