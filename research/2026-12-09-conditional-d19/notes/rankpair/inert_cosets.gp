I0=Mod(x,x^2+1);
seeds=[[23,7,161],[103,7,721],[343,151,1057],[1393,1,1393],[6647,3479,1633]];
pointpairs=[[[-63,1176],[289,4080]],[[847,12936],[5329,385440]],[[-776223/1936,1668168495/85184],[70225/49,12567360/343]],[[970225,955670640],[5286127/961,11757465720/29791]],[[-2083823/1681,2579509800/68921],[-947807/1296,1842223985/46656]]];
check(flag,msg)={ if(!flag,error(msg)) };
locsq2(c)={my(v=valuation(c,2));return(!(v%2) && lift(Mod(c/2^v,8))==1)};
{for(k=1,#seeds,
  [a,b,n]=seeds[k];
  check(gcd(a,b)==1 && issquare((a^2+b^2)/2,&s) && issquare(a*b/n,&m),"Pell seed");
  check(n%16==1 && vecprod(factor(n)[,1])==n,"kernel");
  forprime(p=2,n,if(n%p==0,check(p%8==7,"inert kernel")));
  E=ellinit([-n^2,0]);
  R0=[n*I0*a/b,n^2*(1-I0)*s*m/b^2];
  check(ellisoncurve(E,R0),"Kummer seed");
  rr=ellrank(E);check(rr[1..2]==[2,2],"rank two");
  P=pointpairs[k][1];Q=pointpairs[k][2];
  check(ellisoncurve(E,P) && ellisoncurve(E,Q),"rank points");
  pairs=[[P[1],P[1]-n],[Q[1],Q[1]-n],[P[1]*Q[1],(P[1]-n)*(Q[1]-n)]];
  tor=[[1,1],[-1,-n],[n,2],[-n,-2*n]];
  for(j=1,3,for(l=1,4,check(!(issquare(pairs[j][1]*tor[l][1]) && issquare(pairs[j][2]*tor[l][2])),"independent modulo torsion")));
  G=[P,Q,[-P[1],I0*P[2]],[-Q[1],I0*Q[2]]];
  bound=2;M=matrix(4,2*bound+1,j,k,ellmul(E,G[j],k-bound-1));
  tested=0;loc2=0;sol=0;loc2other=0;solother=0;
  forvec(ex=vector(4,j,[-bound,bound]),
    R=R0;for(j=1,4,R=elladd(E,R,M[j,ex[j]+bound+1]));
    if(#R!=2,next);t=R[1]/n;if(t==I0 || t*(t-1)*(t+1)==0,next);
    check(issquare(norm(t)) && issquare(norm(t+1)/2) && issquare(norm(t-1)/2),"distance ratios");
    c=norm(t-I0)/2;tested++;loc2+=locsq2(c);sol+=issquare(c);
    other=norm(t+I0)/2;
    if(other,loc2other+=locsq2(other);solother+=issquare(other));
    if(issquare(c),print("CANDIDATE ",[n,ex,t]));
    if(other && issquare(other),print("CANDIDATE after torsion ",[n,ex,t]));
  );
  print("n=",n,"  rank=2  ratios=",tested,"  rational scale at 2=",loc2,"  rational scale over Q=",sol,"  second scale at 2=",loc2other,"  second scale over Q=",solother);
)}
{n=161;E=ellinit([-n^2,0]);R0=[529*I0,8993*(1-I0)];P=[-63,1176];Q=[289,4080];
 R=elladd(E,R0,ellsub(E,Q,P));t=R[1]/n;z=(1+I0)*t/(t-I0);
 check(t==(176088+381409*I0)/1974025 && z==-1219/3387-805*I0/9032,"coordinates");
 c=norm(t-I0)/2;
 check(c==1129*(24/1405)^2 && isprime(1129),"residual scale");
 forprime(p=2,7,check(if(p==2,locsq2(c),kronecker(1129,p)==1),"local scale"));
 print("explicit n=161 squared scale N(t-i)/2=1129*(24/1405)^2");
}
