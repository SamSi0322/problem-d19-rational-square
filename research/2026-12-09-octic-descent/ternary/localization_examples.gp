\\ Small unconditional calibrations of both possible increments at 3.
sf(x)=core(numerator(x)*denominator(x));
mulclass(a,b)=[sf(a[1]*b[1]),sf(a[2]*b[2])];
{
for(k=1,2,
 my(n=[31,41][k],theta=x^8-24*n^2*x^4-48*n^4,K=nfinit(theta));
 my(b=bnfinit(K,1),q=idealprimedec(K,3)[1],r=bnrinit(b,idealpow(K,q,2),1));
 if(!bnfcertify(b),error("unconditional class verification"));
 if(b.cyc!=[6] || r.cyc!=if(k==1,[6],[6,3]),error("class invariants"));
 my(E=ellinit([-n^2,0]),U=if(k==1,[[1681/49,29520/343]],[[-9,120],[841,24360]]));
 my(T=Set([[1,1],[-1,-n],[n,2],[-n,-2*n]]));
 if(ellcard(ellinit(E,3))!=4,error("torsion bound"));
 for(j=1,#U,
   my(P=U[j],c=[sf(P[1]),sf(P[1]-n)]);
   if(!ellisoncurve(E,P) || setsearch(T,c),error("Kummer independence"));
   T=setunion(T,Set(apply(v->mulclass(v,c),T)))
 );
 print("n=",n," ordinary=",b.cyc," | ray=",r.cyc," | independent points=",#U);
);
}
quit
