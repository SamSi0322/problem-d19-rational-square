sf(z)=core(numerator(z)*denominator(z));
{
 n=50161; E=ellinit([-n^2,0]); Ts=[[0],[0,0],[n,0],[-n,0]];
 G=[[727758529/14161,4270884257520/1685159],[1646270877797503/6553388209,65451054046957156597368/530516435683177]];
 tor=[[1,1],[-1,-n],[n,2],[-n,-2*n]];
 if(ellrank(E)[1..2]!=[2,2],error("rank"));
 dd=vector(2);
 for(j=1,2,
   P=G[j];if(!ellisoncurve(E,P),error("generator"));
   dd[j]=apply(sf,[P[1],P[1]-n]);
   h=0;idx=0;
   for(l=1,4,R=elladd(E,P,Ts[l]);if(#R==2&&valuation(R[1],2)<0,h=-valuation(R[1],2)/2;idx=l));
   if(dd[j]!=[[1,2],[103,206]][j]||h!=[3,2][j]||idx!=[3,4][j],error("descent, depth or torsion representative"));
   print("G",j," delta=",dd[j]," formal depth=",h," torsion shift=",Ts[idx]);
 );
 for(k=1,3,a=if(bittest(k,0),dd[1],[1,1]);b=if(bittest(k,1),dd[2],[1,1]);d=vector(2,j,sf(a[j]*b[j]));if(setsearch(Set(tor),d),error("dependent modulo rational torsion")));
 print("Algebraic rank two; the displayed generators and full rational 2-torsion span E(Q)/2E(Q).");
}
quit
