{
for(i=1,3,
 t=[23/16,47/33,17/11][i]; m=[17,31,47][i]; c=t^2-2;
 if(!issquare(c/m),error("mark"));
 E=ellinit([0,-(4+t^2)*c,0,4*t^2*c^2,0]);H=[2*c,2*c^2];
 if(!ellisoncurve(E,H)||ellorder(E,H)!=0,error("universal point"));
 forstep(n=1,9,2,
  P=ellmul(E,H,n);q=P[1]/(2*c);
  if(!issquare(q)||!issquare(2-q)||!issquare((t^2-2*q)/c,&h),error("common abscissa",n));
  if(n>1 && q!=1,
   F=ellinit([0,q-2,0,-q^2,(2-q)*q^2]);M=[t^2-q,t*c*h];
   if(!ellisoncurve(F,M)||!issquare((M[1]-(2-q))/m)||!issquare(M[1]+q),error("marked point"))
  )
 );
 U=ellinit([0,2*(3*t^2-4),0,(t^2-4)^2,0]);V=ellinit([0,(4-6*t^2)*c,0,(t^2+2)^2*c^2,0]);
 if(i==1,
  witnesses=[[-825/256,825/2048],[574145843545222641/538517200483385344,320001377983590742153985655/395184014868492601501155328]];
  for(j=1,2,C=[U,V][j]; rb=ellrank(C);
   if(rb[2]!=1 || !ellisoncurve(C,witnesses[j]) || ellorder(C,witnesses[j])!=0,error("required rank one"))
  )
 );
 if(i==2,rb=ellrank(U);tor=elltors(U);
  if(rb[2]!=0 || tor[1]!=4 || tor[2]!=[4],error("rank or torsion"));
  T=tor[3][1];points=vector(3,k,ellmul(U,T,k));
  if(Set(apply(v->v[1],points))!=[0,2147/1089] || issquare(2147/1089),error("torsion abscissas"));
  print("47/33 confocal quotient: rank upper ",rb[2],", torsion abscissas ",Set(apply(v->v[1],points)))
 );
 print(t," verified common class ",m," along odd multiples through nine")
)
}
{
t='t;c=t^2-2;s='s;
v=2-4*s^2/c;A=v+t^2+4*s;C=v+t^2-4*s;
if(A*C!=v^2+2*(3*t^2-4)*v+(t^2-4)^2,error("confocal quotient"));
ambient=[x,x-4*c,x-t^2*c];x0=2*c;
if(prod(i=1,3,subst(ambient[i],x,x0))!=4*c^4,error("H on curve"));
print("Symbolic radical quotient and ellipse section verified")
}
{
 E=ellinit([0,0,0,-1649^2,0]);P=[-1600,15960];Q=[351649/49,202948320/343];
 if(!ellisoncurve(E,P)||!ellisoncurve(E,Q)||ellrank(E)[2]!=2 || #ellrank(E)[4]<2,error("kernel example"));
 print("kernel 1649=17*97: two independent returned points, rank upper two");
}
quit
