ii=Mod(z,z^2+1); n=190001; a=27143; b=7;
E=ellinit([-n^2,0]); P=[368371249,7070148441600]; Q=[-147331351503/829921,21571166695919736/756058031];
s=sqrtint((a^2+b^2)/2); m=sqrtint(a*b/n);
B=[n*ii*a/b,n^2*(1-ii)*s*m/b^2];
cm(V)=[-V[1],ii*V[2]];
atroot(g,r)=polcoef(lift(g),0)+r*polcoef(lift(g),1);
check(ok,msg)=if(!ok,error(msg));
{
check(s^2==(a^2+b^2)/2 && m^2==a*b/n,"seed radicals");
for(k=1,3,check(ellisoncurve(E,[B,P,Q][k]),"global inputs"));
R=ellsub(E,B,ellmul(E,elladd(E,elladd(E,P,Q),cm(P)),2));
W=ellmul(E,R,5); check(ellisoncurve(E,W),"global mixed point");
t=W[1]/n; f=norm(t-ii)/2;
check(issquare(norm(t)) && issquare(norm(t-1)/2) && issquare(norm(t+1)/2),"rational ratios");
d=valuation(f,2);check(d%2==0 && lift(Mod(f/2^d,8))==1,"dyadic scale");
print("n=190001; W=[5](B-[2](P+Q+[i]P)); F_+(W) dyadic valuation ",d,", unit mod 8 equals 1");
for(j=1,2,p=[5,29][j]; eps=[-1,1][j]; ri=sqrt(Mod(-1,p));Ep=ellinit(E,p);
check(ellcard(Ep)==[8,40][j],"finite index progression");
for(k=1,2,root=ri*(-1)^k;U=apply(g->atroot(g,root),W);
 check(ellisoncurve(Ep,U) && U[1]==eps*n*root && ellorder(Ep,U)==4,"signed four-torsion reduction"));
 opposite=norm(t+eps*ii)/2;
 check(valuation(opposite,p)==0 && Mod(opposite,p)==2 && kronecker(2,p)==-1,"opposite scale");
 print("p=",p,"; t reduces to ",eps,"*i at both Gaussian places; opposite-scale residue 2 is nonsquare");
);
}
quit
