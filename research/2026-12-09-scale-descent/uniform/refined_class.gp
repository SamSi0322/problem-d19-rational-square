\\ Show the explicit doubled class representative fails after refinement to modulus six.
assertok(flag,message)=if(!flag,error(message));
ii=Mod(z,z^2+1); n=50161; E=ellinit([-n^2,0]); a=29767; b=23863;
P=[727758529/14161,4270884257520/1685159];
Q=[1646270877797503/6553388209,65451054046957156597368/530516435683177];
cm(V)=[-V[1],ii*V[2]];
j=ffgen(Mod(1,23)*(z^2+1),'j);
res(v)={my(f=lift(v));return(polcoef(f,0)+j*polcoef(f,1))};
{
s=sqrtint((a^2+b^2)/2); h=sqrtint(a*b/n);
assertok(s^2==(a^2+b^2)/2 && h^2==a*b/n,"seed coefficients");
B=[n*ii*a/b,n^2*(1-ii)*s*h/b^2];
for(k=1,3,assertok(ellisoncurve(E,[B,P,Q][k]),"point"));
W=elladd(E,B,elladd(E,ellmul(E,elladd(E,P,Q),-3),cm(elladd(E,P,ellmul(E,Q,3)))));
ep=ellinit([-n^2,0],j); w=apply(res,W);
assertok(w==[22+j*0,7+j*0],"W reduction");
e0=ellinit([-n^2,0],23);
assertok(ellcard(e0)==24 && ellgroup(e0)==[12,2],"local group");
print("E(F_23) invariants ",ellgroup(e0),"; reduction W = (22,7)");
T=[[0],[0*j,0*j],[n+0*j,0*j],[-n+0*j,0*j]];
expected_t=[12,21,20,8]; expected_A=[15,14,5,21];
for(k=1,4,
  V=elladd(ep,w,T[k]);
  assertok(#V==2,"pole");
  t=V[1]/n; A=(t-j)^24/2;
  assertok(t==expected_t[k]+0*j && A==expected_A[k]+0*j && A^11==-1,"scale class");
  print("torsion index ",k,": t=",expected_t[k],", A=",expected_A[k],", nonsquare");
);
print("No square scale in W+6H_23 (all reductions of 6H_23 are rational 2-torsion)");
}
quit
