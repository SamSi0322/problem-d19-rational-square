\\ Illustrate the exact valuation identities over Q(i). These finite shifts are
\\ a regression test for the formulas; sufficiency and completeness are proved in the note.
I2=Mod(t,t^2+1);
v2K(s)=if(s==0,+oo,valuation(norm(s+0*I2),2)/2);
must(c,msg)=if(!c,error(msg));
cm2(P)=if(#P==1,P,[-P[1],I2*P[2]]);
{
checkseed(n,u,v,r)=
  my(E=ellinit([-n^2,0]),k=u+v,B=[I2*k^2,(I2-1)*r*k^2],P=[r^2,2*u*v*r],T=[[0],[0,0],[n,0],[-n,0]],moves=0,low=0);
  must(v^2-u^2==n && u^2+v^2==r^2 && ellisoncurve(E,B) && ellisoncurve(E,P),"seed");
  for(j=1,4,
    my(V=elladd(E,B,T[j]),d=1+valuation(if(j<=2,u,v),2));
    must(v2K(V[1]-n*I2)==d && v2K(V[2])==1/2,"initial valuation");
    for(a=-2,2,for(b=-2,2,
      my(H=elladd(E,ellmul(E,P,2*a),cm2(ellmul(E,P,2*b))),Q=elladd(E,V,H));
      must(v2K(Q[1]-V[1])>=7/2,"formal depth");
      if(d<=3,must(valuation(norm(Q[1]-n*I2)/2,2)==2*d-1,"odd anchor valuation");low++);
      moves++
    ))
  );
  print("n=",n,"  leg valuations=",[valuation(u,2),valuation(v,2)],"  shifts checked=",moves,"  forced odd valuations=",low)
}
checkseed(7,3,4,5);
checkseed(161,8,15,17);
checkseed(50161,2952/119,26815/119,26977/119);
quit
