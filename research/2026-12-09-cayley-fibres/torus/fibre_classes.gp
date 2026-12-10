\\ Two unconditional elliptic Kummer exclusions on globally investigated fibres.
sf(u)=core(numerator(u)*denominator(u));
pairprod(a,b)=[sf(a[1]*b[1]),sf(a[2]*b[2])];
{
kummer(P,roots)=
  if(#P==1,return([1,1]));
  my(X=P[1]);
  vector(2,j,if(X==roots[j],sf(prod(k=1,3,if(k==j,1,X-roots[k]))),sf(X-roots[j])));
}
{
my(z=7225/948,L=(z+2)/(z-2),t=1/L,D=t*(1+t),r=(1+t)/2);
my(roots=[0,D,D*r],E=ellinit([0,-D*(1+r),0,D^2*r,0]));
my(V=[8356331709738169369/6801911221023632196,79748640359452082748284123/185748455347387908483589704]);
if(!ellisoncurve(E,V),error("rank witness"));
my(H=Set([[1,1]]));
for(j=1,4,my(P=if(j==4,V,[roots[j],0]),v=kummer(P,roots));H=setunion(H,Set(apply(a->pairprod(v,a),H))));
my(rk=ellrank(E)[1..2],target=[1,sf(-L)]);
if(rk!=[1,1] || #H!=8 || setsearch(H,target),error("Kummer exclusion"));
print("z=",z," lambda=",L," reciprocal Legendre twist rank ",rk);
print("full two-descent image ",H);
print("missing constant class ",target);
my(z0=((1506^2-1)/(2*1506))^2,L0=(z0+2)/(z0-2),c=(1+L0)/2,N=numerator(c),den=denominator(c));
my(E0=ellinit([0,1-L0,0,-L0,0]),rk0=ellrank(E0)[1..2]);
my(primes=Set(concat(Vec(factor(den)[,1]),Vec(factor(2*N-den)[,1]))));
if(rk0!=[0,0] || elltors(E0)[2]!=[2,2] || sf(c)==1 || sf(c)==sf(1+L0),error("rank-zero obstruction"));
if(lift(Mod(c,8))!=1 || !vecmin(apply(q->kronecker(2,q)==1,primes)),error("local covering"));
print("z=",z0," lambda=",L0," unconditionally rank-zero L_lambda");
print("c=",c," with sf(c)=",sf(c)," and sf(1+lambda)=",sf(1+L0));
print("odd branch primes requiring sqrt(2) ",primes,"; c = 1 mod 8");
}
quit
