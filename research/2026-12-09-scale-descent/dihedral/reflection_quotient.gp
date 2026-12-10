ii=Mod(z,z^2+1);
rat(q)=simplify(liftall(q));
ratroots(f)=apply(q->-polcoef(q,0)/polcoef(q,1),select(q->poldegree(q)==1,Vec(factor(f)[,1])));
assertok(flag,msg)=if(!flag,error(msg));
{
quotient(n,B)=
  my(E=ellinit([-n^2,0]), Bc=apply(conj,B),S=[n,0],K=apply(rat,ellsub(E,S,elladd(E,B,Bc))),xm,ym,tr,tc,la,lc,nu,nuc,beta,kel,h,rad,v,fac,M=1,lead,s,EE);
  assertok(ellisoncurve(E,B) && #K==2 && K[2]!=0,"point or slope chart degeneracy");
  assertok(issquare(rat(norm(B[1]/n-1))/2,&beta) && beta!=0,"seed missing normalized minus distance");
  xm=Mod(x,x^2+(K[1]-y^2)*x+y^2*K[1]+2*y*K[2]+K[1]^2-n^2);
  ym=y*(xm-K[1])-K[2];
  la=(ym-B[2])/(xm-B[1]); lc=(ym-Bc[2])/(xm-Bc[1]);
  tr=(la^2-xm-B[1])/n; tc=(lc^2-xm-Bc[1])/n;
  nu=ym+la*(n-xm); nuc=ym+lc*(n-xm);
  kel=nu*nuc/(2*n^2*(xm-n)*beta);
  assertok(kel^2==(tr-1)*(tc-1)/2,"line intercept");
  rad=(tr-ii)*(tc+ii)/2; v=rat(lift(rad*(1+1/kel)^2));
  assertok(poldegree(numerator(v),x)<=0 && poldegree(denominator(v),x)<=0,"slope invariance");
  v=simplify(polcoef(v,0,x)); fac=factor(numerator(v)*denominator(v));
  for(k=1,matsize(fac)[1],if(fac[k,2]%2,M*=fac[k,1]));
  lead=simplify(pollead(numerator(v))*pollead(denominator(v))/pollead(M));
  M=simplify(core(numerator(lead)*denominator(lead))*M);
  assertok(issquare(v/M) && poldegree(M)==4 && poldegree(gcd(M,deriv(M,y)))==0,"reflection quartic");
  EE=ellminimalmodel(ellinit(ellfromeqn(x^2-M)));
  print("n=",n," reflection quartic=",M); print("  minimal Jacobian=",EE[1..5]," torsion=",elltors(EE)[2]);
  my(r=ellrank(EE));print("  algebraic rank interval=",r[1..2]);
  if(n==50161,
    my(H=4*M^2*deriv(deriv(deriv(M,y),y),y)-6*M*deriv(M,y)*deriv(deriv(M,y),y)+3*deriv(M,y)^3);
    my(candidates=Set(concat(ratroots(M),ratroots(H))));
    print("  rational branch or order-four-contact abscissas=",candidates);
    my(lifts=select(u->issquare(subst(M,y,u)),candidates));
    print("  rational lifts=",lifts,"; square leading coefficient=",issquare(pollead(M)));
    assertok(r[2]==0 && elltors(EE)[2]==[2,2] && !issquare(pollead(M)),"rank, torsion and infinity");
    for(j=1,#lifts,my(u=lifts[j], disc=(K[1]-u^2)^2-4*(u^2*K[1]+2*u*K[2]+K[1]^2-n^2));
      assertok(!issquare(disc),"unexpected rational preimage on E");
      print("  lift to original base at ",u,": discriminant class ",core(numerator(disc)*denominator(disc)));
    );
  );
  return(EE);
}
{
for(k=1,4,
  my(row=[[23,7,161],[103,7,721],[29767,23863,50161],[15463,11287,79009]][k],a=row[1],b=row[2],n=row[3]);
  my(s=sqrtint((a^2+b^2)/2),m=sqrtint(a*b/n),B=[n*ii*a/b,n^2*(1-ii)*s*m/b^2]);
  my(EE=quotient(n,B));
  if(k==1,assertok(EE[1..5]==[1,0,0,-130145,17807712] && ellrank(EE)[1..2]==[1,1],"n=161 rank certificate"));
)
}
quit
