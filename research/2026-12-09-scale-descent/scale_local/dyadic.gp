cm(P)=if(#P==1,P,[-P[1],ii*P[2]]);
lsq(z)={my(v=valuation(z,2));return(z!=0 && v%2==0 && lift(Mod(z/2^v,8))==1)};
ii=Mod(x,x^2+1);
{
  n=50161;a=29767;b=23863;
  if(!issquare(a*b/n,&m)||!issquare((a^2+b^2)/2,&j),error("marked seed"));
  u=(a-b)/(2*m);v=(a+b)/(2*m);rho=j/m;k=u+v;
  E=ellinit([-n^2,0]);
  B=[ii*k^2,(ii-1)*rho*k^2];Q=[rho^2,2*u*v*rho];
  if(!ellisoncurve(E,B)||elladd(E,B,cm(B))!=Q,error("CM trace identity"));
  if(valuation(u,2)!=3,error("marked depth"));
  pts=[[727758529/14161,4270884257520/1685159],[1646270877797503/6553388209,65451054046957156597368/530516435683177]];
  Ts=[[0],[0,0],[n,0],[-n,0]];G=0;
  for(r=1,#pts,for(j=1,#Ts,R=elladd(E,pts[r],Ts[j]);if(#R==2 && valuation(R[1],2)==-4,G=R)));
  if(G==0||!ellisoncurve(E,G),error("depth-two global point"));
  print("n=50161: marked depth k=3 and closure depth h=2, eta=1.");
  for(r=0,1,for(s=0,1,
    ok=0;
    for(j=0,7,for(l=0,7,
      R=ellmul(E,G,r+2*j);S=ellmul(E,G,s+2*l);
      W=elladd(E,B,elladd(E,R,cm(S)));
      val=norm(W[1]-ii*n)/2;
      if(lsq(val),if(!ok,print("  ordered bits ",r,s," witness multipliers ",[r+2*j,s+2*l]));ok=1;break(2))
    ));
    if(ok!=(r||s),error("dyadic classification disagrees with explicit witnesses"));
  ));
  print("  ordered bits 00 excluded for the entire fixed global classes by the parity identity.");
}
quit
