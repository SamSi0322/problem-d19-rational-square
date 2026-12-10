\\ Exact global seed and local congruences for the signed 4-torsion construction.
I0=Mod(x,x^2+1); n=50161; E=ellinit([-n^2,0]); a=29767; b=23863;
ss=sqrtint((a^2+b^2)/2); mm=sqrtint(a*b/n);
R0=[n*I0*a/b,n^2*(1-I0)*ss*mm/b^2];
P=[727758529/14161,4270884257520/1685159];
Q=[1646270877797503/6553388209,65451054046957156597368/530516435683177];
cm(V)=[-V[1],I0*V[2]];
spec(z,root)={my(f=lift(z));return(polcoef(f,0)+root*polcoef(f,1))};
must(predicate)={if(!predicate,error("failed exact check"))};
R=R0;G=[P,Q,cm(P),cm(Q)];for(j=1,4,R=ellsub(E,R,G[j]));
must(ss^2==(a^2+b^2)/2&&mm^2==a*b/n&&ellisoncurve(E,R)&&ellisoncurve(E,R0));
for(j=1,4,must(ellisoncurve(E,G[j])));
t=R[1]/n; test=norm(t-I0)/2;
must(issquare(norm(t))&&issquare(norm(t-1)/2)&&issquare(norm(t+1)/2));
must(valuation(test,2)==8&&Mod(test/2^8,8)==1);
must(valuation(norm(t-I0),2)==9);
must(valuation(norm(R[1]),2)==0&&valuation(norm(R[2]),2)>=0);
D=ellmul(E,R,4); V=ellmul(E,P,2);
must(valuation(norm(D[1]/D[2]),2)==10&&valuation(V[1]/V[2],2)==4);
must(valuation(norm(D[1]),2)==-20 && valuation(V[1],2)==-8);
print("n=50161; seed has rational ratios and passes the dyadic scale test");
L=80*2^12; M=lift(chinese(Mod(0,5*29^3*97^3),Mod(1,2^14)));
gam=(2+5*I0)*(4+9*I0);must(norm(gam)==29*97);
{for(j=1,2,
 p=[29,97][j]; eps=[1,-1][j];i1=[12,22][j]; depth=[];
 epf=ellinit(E,p);must(ellcard(epf)==[40,80][j]);
 for(sign=0,1,
   ri=(-1)^sign*Mod(i1,p); Rbar=apply(z->spec(z,ri),R);
   Rfive=ellmul(epf,Rbar,5);
   must(#Rfive==2 && Rfive[1]==eps*n*ri);
   prec=O(p^70);ep=ellinit([-n^2+prec,prec]);
   rpad=sqrt(-1+prec); if(lift(Mod(rpad,p))!=lift(ri),rpad=-rpad);
   Rp=apply(z->spec(z,rpad),R); Cp=apply(z->z+prec,P);
   Rbig=ellmul(ep,Rp,M);
   U=ellmul(ep,Cp,L);
   must(valuation(U[1]/U[2],p)==1);
   gi=spec(gam,rpad);
   \\ [gam]U = Re(gam)U + Im(gam)[i]U, including at the conjugate embedding.
   A=ellmul(ep,U,polcoef(lift(gam),0));
   B=ellmul(ep,[-U[1],rpad*U[2]],polcoef(lift(gam),1));
   S=elladd(ep,Rbig,elladd(ep,A,B));
   k=valuation(S[1]/n-eps*rpad,p);
   must(k==1+valuation(gi,p)); depth=concat(depth,k);
 );
 must(vecsum(depth)==3);
 print("p=",p,"; eps=",eps,"; two contact depths ",depth,"; odd norm valuation 3");
)}
print("M=",M,"; L=",L,"; Gaussian multiplier=",lift(gam));
