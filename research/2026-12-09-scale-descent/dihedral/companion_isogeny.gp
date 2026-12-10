ii=Mod(z,z^2+1);
rat(q)=simplify(liftall(q));
assertok(flag,msg)=if(!flag,error(msg));
{
quotient(n,B,h)=
  my(E=ellinit([-n^2,0]), Bc=apply(conj,B),S=[h*n,0],K=apply(rat,ellsub(E,S,elladd(E,B,Bc))),xm,ym,tr,tc,la,lc,nu,nuc,beta,kel,rad,v,fac,M=1,lead,s,EE);
  assertok(ellisoncurve(E,B) && #K==2 && K[2]!=0,"point or slope chart degeneracy");
  assertok(issquare(rat(norm(B[1]/n-h))/2,&beta) && beta!=0,"seed missing normalized minus distance");
  xm=Mod(x,x^2+(K[1]-y^2)*x+y^2*K[1]+2*y*K[2]+K[1]^2-n^2);
  ym=y*(xm-K[1])-K[2];
  la=(ym-B[2])/(xm-B[1]); lc=(ym-Bc[2])/(xm-Bc[1]);
  tr=(la^2-xm-B[1])/n; tc=(lc^2-xm-Bc[1])/n;
  nu=ym+la*(h*n-xm); nuc=ym+lc*(h*n-xm);
  kel=nu*nuc/(2*n^2*(xm-h*n)*beta);
  assertok(kel^2==(tr-h)*(tc-h)/2,"line intercept");
  rad=(tr-ii)*(tc+ii)/2; v=rat(lift(rad*(1+1/kel)^2));
  assertok(poldegree(numerator(v),x)<=0 && poldegree(denominator(v),x)<=0,"slope invariance");
  v=simplify(polcoef(v,0,x)); fac=factor(numerator(v)*denominator(v));
  for(k=1,matsize(fac)[1],if(fac[k,2]%2,M*=fac[k,1]));
  lead=simplify(pollead(numerator(v))*pollead(denominator(v))/pollead(M));
  M=simplify(core(numerator(lead)*denominator(lead))*M);
  assertok(issquare(v/M) && poldegree(M)==4 && poldegree(gcd(M,deriv(M,y)))==0,"reflection quartic");
  EE=ellminimalmodel(ellinit(ellfromeqn(x^2-M)));
  return(EE);
}
phi=polmodular(2);
{
for(k=1,4,
  my(row=[[23,7,161],[103,7,721],[29767,23863,50161],[15463,11287,79009]][k],a=row[1],b=row[2],n=row[3]);
  my(s=sqrtint((a^2+b^2)/2),m=sqrtint(a*b/n),B=[n*ii*a/b,n^2*(1-ii)*s*m/b^2]);
  assertok(2*s^2==a^2+b^2 && n*m^2==a*b,"seed parameters");
  my(ep=quotient(n,B,1),em=quotient(n,B,-1));
  assertok(subst(subst(phi,x,ep.j),y,em.j)==0,"modular polynomial");
  print("n=",n," other minimal Jacobian=",em[1..5]," ; Phi_2(j+,j-)=0");
)
}
quit
