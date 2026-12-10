\\ A complete arithmetic progression of six independent anchor squareclasses.
I0=Mod(x,x^2+1); n=50161; E=ellinit([-n^2,0]); a=29767; b=23863;
s2=(a^2+b^2)/2; m2=a*b/n;
check(v,msg)={if(!v,error(msg))};
check(issquare(s2,&s)&&issquare(m2,&mm),"seed");
B=[n*I0*a/b,n^2*(1-I0)*s*mm/b^2];
M=[727758529/14161,-4270884257520/1685159];
Q=[1646270877797503/6553388209,65451054046957156597368/530516435683177];
W=elladd(E,B,Q);cm(V)=[-V[1],I0*V[2]];
spec(z,root)={my(f=lift(z));return(polcoef(f,0)+root*polcoef(f,1))};
check(ellisoncurve(E,W)&&ellisoncurve(E,Q)&&elladd(E,B,apply(conj,B))==M&&cm(B)==apply(conj,B),"trace");
{
 tors=[[1,1],[-1,-n],[n,2],[-n,-2*n]];
 check(elltors(E)[2]==[2,2],"rational torsion");
 for(mask=1,3,
  d1=if(bittest(mask,0),M[1],1)*if(bittest(mask,1),Q[1],1);
  d2=if(bittest(mask,0),M[1]-n,1)*if(bittest(mask,1),Q[1]-n,1);
  for(k=1,4,check(!issquare(d1*tors[k][1]) || !issquare(d2*tors[k][2]),"independence"));
 );
 t=W[1]/n;check(issquare(norm(t))&&issquare(norm(t+1)/2)&&issquare(norm(t-1)/2),"ratios");
 basis=matrix(0,9); chosen=List(); counts=List();
 den=lcm(vector(4,j,denominator(polcoef(lift(W[1+(j>2)]),(j-1)%2))));
 forprime(p=7,5000,
  if(p%4!=1 || n%p==0 || den%p==0,next);
  ep=ellinit([-n^2,0],p); ri=sqrt(Mod(-1,p));
  Us=apply(z->spec(z,ri),W); Vs=apply(z->spec(z,-ri),W);
  check(ellisoncurve(ep,Us) && ellisoncurve(ep,Vs),"reduction");
  vals=List([Mod(2,p),Mod(3,p),Mod(5,p)]); ok=1;
  for(j=1,3,
    k=[5,7,15][j]; U=ellmul(ep,Us,k); V=ellmul(ep,Vs,k);
    if(#U!=2 || #V!=2,ok=0;break);
    forstep(es=-1,1,2,listput(vals,(U[1]/n-es*ri)*(V[1]/n+es*ri)/2));
  );
  if(!ok || !prod(j=1,#vals,vals[j]),next);
  row=matrix(1,9,i,j,(1-kronecker(lift(vals[j]),p))/2);
  cand=matconcat([basis;row]);
  if(matrank(Mod(cand,2))>#chosen,listput(chosen,p);listput(counts,ellcard(ep));basis=cand);
  if(#chosen==9,break);
 );
 check(#chosen==9,"nine independent quadratic characters");
 period=lcm(Vec(counts)); check(period%2==0,"odd progression");
 print("n=50161; W=B+Q; both trace directions independent; three square ratios");
 print("good split character primes ",Vec(chosen)); print("elliptic group orders ",Vec(counts));
 print("rank ",matrank(Mod(basis,2))," for [2,3,5] and both scales at m,m+2,3m");
 print("the same matrix certifies every m congruent to 5 modulo ",period);
}
