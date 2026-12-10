\\ Exact squareclass certificate for both signs of an affine multiplier pattern.
I0=Mod(x,x^2+1); n=161; E=ellinit([-n^2,0]);
B=[529*I0,8993*(1-I0)]; P=[-63,1176]; W=elladd(E,B,P);
check(b,s)={if(!b,error(s))};
M=elladd(E,B,apply(conj,B)); check(M==[289,-4080],"trace");
check(elltors(E)[2]==[2,2],"rational torsion");
{
 tors=[[1,1],[-1,-n],[n,2],[-n,-2*n]];
 for(mask=1,3,
   d1=if(bittest(mask,0),P[1],1)*if(bittest(mask,1),289,1);
   d2=if(bittest(mask,0),P[1]-n,1)*if(bittest(mask,1),289-n,1);
   for(k=1,#tors,check(!issquare(d1*tors[k][1]) || !issquare(d2*tors[k][2]),"independence mod torsion"));
 );
 print("n=161, seed B+P, independent real trace directions certified by two-descent");
 m=5; idx=[m,m+2,3*m]; vals=List([2,3,5]);
 for(j=1,#idx,
   T=ellmul(E,W,idx[j]); t=T[1]/n;
   check(issquare(norm(t)) && issquare(norm(t-1)/2) && issquare(norm(t+1)/2),"ratios");
   listput(vals,norm(t-I0)/2);listput(vals,norm(t+I0)/2);
 );
 vals=Vec(vals); basis=matrix(0,#vals); prime_list=List();
 forprime(p=7,5000,
   if(sum(j=1,#vals,abs(valuation(vals[j],p))),next);
   row=matrix(1,#vals,i,j,(1-kronecker(lift(Mod(vals[j],p)),p))/2);
   cand=matconcat([basis;row]);
   if(matrank(Mod(cand,2))>#prime_list,listput(prime_list,p);basis=cand);
   if(#prime_list==#vals,break);
 );
 check(#prime_list==9,"independence among all nine squareclasses");
 print("indices ",idx,", both anchor scales at each; independent modulo <2,3,5>");
 print("rank 9 quadratic-character certificate, primes ",Vec(prime_list));
}
