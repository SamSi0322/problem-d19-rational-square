assertok(b,msg)=if(!b,error(msg));
v(q)=valuation(q,2);
{
my(M=151878188408832*x^4-614217517103167488*x^3-7641305269011546624*x^2+2542209166362893910271200*x-2570171082659624383449678650,
   X0=36067977370225/8714304,Y0=-216596176782942484745/25724625408,n=50161);
my(D=(X0-x^2)^2-4*(x^2*X0+2*x*Y0+X0^2-n^2));
my(U=[42067775/20664,102027961/50184],depths=[]);
for(j=1,2,
  my(u=U[j],F=subst(M,x,x+u),w=subst(D,x,x+u),a=polcoef(F,4),b=polcoef(F,3),c=polcoef(F,2),d=polcoef(F,1),e,change);
  assertok(issquare(polcoef(F,0),&e) && e!=0,"rational marked point");
  my(E=ellinit([0,c,0,b*d-4*e^2*a,e^2*b^2+a*d^2-4*a*e^2*c]),J=ellminimalmodel(E,&change));
  assertok(J[1..5]==[1,0,0,-37805987175256765,2829278198158203658221992],"minimal Jacobian");
  my(C=change[1],r=change[2],s=change[3],t=change[4],found=0);
  for(k=1,100,
    my(vx=2*v(C)-2*k,vy=3*v(C)-3*k,vd=k+v(2*e)-v(C));
    if(vx>=v(r) || vy>=min(v(s)+vx,v(t)),next);
    if(2*vx>=v(4*e^2*a) || v(2*e)+vy>=min(v(d)+vx,v(2*e^2*b)),next);
    if(vecmin(vector(4,l,v(polcoef(w,l))+l*vd-v(polcoef(w,0))))<3,next);
    print("u=",u," for every formal depth k >= ",k,": v2(u(P)-u) = k+",v(2*e)-v(C),"; Delta(u(P))/Delta(u) = 1 mod 8");
    depths=concat(depths,k); found=1;break;
  );
  assertok(found,"failed to certify formal neighborhood");
);
assertok(vecmax(depths)==3,"marked formal neighborhoods");
my(e1=451064432,e2=447001391,e3=-898065824,J=ellinit([1,0,0,-37805987175256765,2829278198158203658221992]));
assertok((x-e1)*(x-e2)*(x-e3)==x^3+x^2+16*J.a4*x+64*J.a6,"rational roots");
for(j=1,2,my(d=e1-[e2,e3][j],v2=v(d));assertok(v2%2==0 && lift(Mod(d/2^v2,8))==1,"2-adic half of rational two-torsion"));
assertok(valuation(J.disc,2)==0 && ellcard(ellinit(J[1..5],2))==4,"good reduction");
print("two root differences above x=451064432 have even valuations and unit 1 mod 8");
print("a sufficient Selmer level for the pullback obstruction is 4");
}
quit
