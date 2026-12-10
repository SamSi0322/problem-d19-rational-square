{
 data=[[156401,[7,22343],43687,22343,2],[324911,[31,47,223],13583,6913,3]];
 for(j=1,#data,
  [n,ps,a,b,rank_expected]=data[j];
  if(factor(n)[,1]~!=ps||vecprod(ps)!=n,error("factorization"));
  if(!issquare(a*b/n,&m)||!issquare((a*a+b*b)/2,&s),error("seed"));
  v=(a+b)/(2*m);u=(a-b)/(2*m);rho=s/m;
  if(v*v-u*u!=n||u*u+v*v!=rho*rho,error("shift"));
  E=ellinit([-n*n,0]);r=ellrank(E);
  if(r[1..2]!=[rank_expected,rank_expected],error("rank"));
  if(n<=25000||[1,31][j]!=n%80,error("basic filters"));
  if(j==1,if(kronecker(n,3)!=-1||kronecker(22343,7)!=-1||kronecker(n,11)!=1,error("signs")),for(k=1,#ps,if(kronecker(ps[k],11)!=1,error("11-signs"))));
  print("n=",n,"  primes=",ps,"  rank=",r[1..2],"  u=",u,"  v=",v,"  rho=",rho);
 )
}
