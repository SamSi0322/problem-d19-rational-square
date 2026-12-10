\\ PARI/GP exact arithmetic in Q(i)(r,v), v^2 = r^3-r.
must(ok,msg)=if(!ok,error(msg));
vv=Mod(x,x^2-(y^3-y)); ii=Mod(z,z^2+1);
chart(r,v,i)={
  my(h=(1-i+v)/(i-r), t=h^2-i-r, L=(1-i)*(1+h));
  my(m=(-v-h*(r-t))/(t-1), a=v*(t-i)/(r*L));
  my(c=(1+i)*(t-i)^2/(2*(t-1)), b=-(r+1)/r);
  must(a^2==b*c && L^2==(i-1)*(r-1)*(t-1),"chord scaling");
  return([m,a]);
};
f=chart(y,vv,ii); g=chart((1-y)/(1+y),2*vv/(y+1)^2,ii); h=chart(y,-vv,-ii);
must(g==f && h==[f[1],-f[2]],"descent sign");
print("Function-field chord, Legendre scaling and both Galois signs verified");
parammu(r,v,i)=i*v/(r+1);
parameta(r)=(r^2+2*r-1)/(r+1);
rprime=(1-y)/(1+y); vprime=2*vv/(y+1)^2;
must(parammu(y,vv,ii)==parammu(rprime,vprime,ii) && parameta(y)==-parameta(rprime),"parameter descent");
lam=parammu(y,vv,ii)^2; dis=lam^2-6*lam+1; b=-(y+1)/y;
must(lam==y*(1-y)/(1+y) && dis==parameta(y)^2,"base classes");
must((y^2+1)^2/(4*(y^3-y))==-(lam-1)^2/(4*lam),"trace parameter doubling");
traceX=(1+lam)^2/dis;
must((1+traceX)/(1-traceX)==-(lam-1)^2/(4*lam),"trace coordinates");
must((traceX-1)/2==4*lam/dis && (traceX+1)/2==(lam-1)^2/dis,"marks");
{
my(es=[0,1,lam],ds=[lam,1-lam,lam*(lam-1)],expect=[-(y^2+2*y-1)/y,(y^2+1)/y,-(y^2+1)/y]);
for(j=1,3,must(b^2*ds[j]-(1+b*es[j])^2-1==expect[j],"4-torsion resultant"));
}
print("Trace reconstruction and three torsion exclusions verified");
{
my(rows=[[23,7,161],[103,7,721],[29767,23863,50161],[15463,11287,79009]]);
my(models=[[1,0,0,-130145,17807712],[1,0,0,-38998905,86670923625],[1,0,0,-37805987175256765,2829278198158203658221992],[1,0,0,-23406554752857655,1378164056569771168882400]]);
for(j=1,4,
 my(a=rows[j][1],b=rows[j][2],n=rows[j][3],m=sqrtint(a*b/n),s=sqrtint((a^2+b^2)/2));
 must(n*m^2==a*b && 2*s^2==a^2+b^2,"seed");
 my(u=(a-b)/(2*m),v=(a+b)/(2*m),rho=s/m,q=u/(rho+v));
 my(E=ellinit([0,n*(1+q^2),0,n^2*q^2,0]),Em=ellminimalmodel(E));
 must(Em[1..5]==models[j] && elltors(Em)[2]==[2,2],"seed quotient");
 print(n," mu=",q," model=",Em[1..5]," tors=",elltors(Em)[2]);
);
}
quit
