assertok(b,msg)=if(!b,error(msg));
local_sq(q,p)={if(!q,return(0)); my(v=valuation(q,p),u=q/p^v); return(v%2==0 && if(p==2,lift(Mod(u,8))==1,issquare(Mod(u,p))));}
{
my(f1=8714304*x^2-35241914736*x+35629542741997,
   f2=8714304*x^2-36067977370225,
   f3=2904768*x^2+11747304912*x-36504656764741);
my(M=151878188408832*x^4-614217517103167488*x^3-7641305269011546624*x^2+2542209166362893910271200*x-2570171082659624383449678650,
   Kx=36067977370225/8714304,Ky=-216596176782942484745/25724625408,n=50161);
my(disc=(Kx-x^2)^2-4*(x^2*Kx+2*x*Ky+Kx^2-n^2));
assertok(M==2*f1*f2 && 8714304^2*disc==3*f1*f3,"quartic identities");
my(F=f1*f2*f3,bad=Vec(factor(poldisc(F)*pollead(F))[,1]));
assertok(bad==[2,3,5,31,41,103,173,487],"bad support");
print("primes dividing the sextic discriminant or its leading coefficient: ",bad);
my(ps=setunion(bad,Set(primes([2,36]))),us=[-7/8,1/3,0,0,-52,0,0,0,-2,3,0,-1/41,0,0,0]);
assertok(#ps==#us,"witness list size");
for(j=1,#ps,
  my(p=ps[j],u=us[j],v=subst(M,x,u),w=subst(3*f1*f3,x,u));
  assertok(local_sq(v,p) && local_sq(w,p),"local smooth witness");
  print("p=",p," u=",u," two nonzero local squares; valuations ",[valuation(v,p),valuation(w,p)]);
);
assertok(pollead(M)>0 && pollead(3*f1*f3)>0,"real infinity");
assertok((37+1)^2>36*37,"Weil lower bound at 37");
my(E=ellinit([1,0,0,-37805987175256765,2829278198158203658221992]),rd=ellrank(E));
assertok(rd[1..3]==[0,0,2] && elltors(E)[2]==[2,2],"rank, pairing, torsion");
assertok(valuation(E.disc,2)==0 && ellcard(ellinit(E[1..5],2))==4,"good reduction at 2");
assertok(lift(Mod(-924509,8))==3 && lift(Mod(1287605,8))==5,"two local nonlifts");
print("J has good reduction at 2 with 4 special-fiber points; discriminant units mod 8 are [3, 5]");
print("Jacobian: algebraic rank bounds and Cassels pairing rank ",rd[1..3]);
}
quit
