\\ Certified rank upper bounds by 2-descent, lower bounds by explicit rational points.
n=161;
sf(v)=core(numerator(v)*denominator(v));
reflect(a)=ellinit([0,n*(1+a^2),0,n^2*a^2,0]);
d(a)=a^4-6*a^2+1;
localSq(u,p)={my(v=valuation(u,p));return(v%2==0 && if(p==2,lift(Mod(u/p^v,8))==1,kronecker(lift(Mod(u/p^v,p)),p)==1));}
{
fullrank(E,R,P)=
  my(H=Set([[1,1]]),V=concat(apply(x->[x,0],R),P));
  for(i=1,#V,
    my(Q=V[i],x=Q[1]);
    if(!ellisoncurve(E,Q),error("off-curve witness"));
    my(D=vector(2,j,sf(if(x==R[j],prod(h=1,3,if(h==j,1,x-R[h])),x-R[j]))));
    H=setunion(H,Set(apply(v->[sf(D[1]*v[1]),sf(D[2]*v[2])],H)))
  );
  if(#H!=4*2^#P || ellrank(E)[2]!=#P,error("Mordell-Weil rank certificate"));
  print("roots=",R,"; rational generators modulo torsion and 2=",P,"; full Kummer image size=",#H);
  return(#P);
}
{
my(a1=1/4,b1=80/233,b2=8/25,pars=[a1,b1,b2],Vref=[[[784,24255]],[[-1610000/68121,509243966000/4142642373]],[[-9016/125,1866312/3125],[-1449/25,311052/625]]],rr=vector(3));
for(j=1,3,my(a=pars[j]);rr[j]=fullrank(reflect(a),[0,-n,-n*a^2],Vref[j]));
my(Ds=[375130,25700430,161,301070],Ws=[[],[[-7452908891691750097103430/3919364367331008966841,274991287604635326686620089375818019203400/245371128280383834757128801545389]],[[-63,1176],[289,4080]],[[-53412436/841,1808839644612/24389]]],cr=vector(4));
for(j=1,4,my(D=Ds[j]);cr[j]=fullrank(ellinit([-D^2,0]),[0,D,-D],Ws[j]));
for(i=1,2,
  my(a=a1,b=if(i==1,b1,b2),q);
  if(!issquare(d(a)*d(b),&q) || sf(d(a))!=n || sf(d(b))!=n,error("marking"));
  my(ms=[((1+a^2)*(1+b^2)+q)/4,((1+a^2)*(1+b^2)-q)/4]);
  my(ds=[sf(2*n*a*b),sf(2*n*(1-a^2)*(1-b^2))]);
  if(ds!=[Ds[2*i-1],Ds[2*i]] || (i==1 && (!localSq(ms[2],2) || !localSq(ms[2],3))),error("test profile"));
  print("n=",n," a=",a," b=",b,"; reflection ranks ",rr[1]," and ",rr[i+1]);
  print("Cayley cross-twists ",ds,"; exact ranks ",[cr[2*i-1],cr[2*i]]);
  print("scale signs (+,-) at 2 and 3 ",apply(x->[localSq(x,2),localSq(x,3)],ms));
);
}
quit
