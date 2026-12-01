\\ Rigorous nonvanishing at 1 via explicitly bounded integer Horner summation.
\\ Use gp -fq -s 2G analytic.gp (or automatic parisizemax below). Input model B(N) has one rational 2-torsion point.
default(parisizemax, 2500000000);
cert(n,C,N,second=1)={
  my(c=n^2-2,E=if(second,ellinit([0,(4-6*n^2)*c,0,((n^2+2)*c)^2,0]),ellinit([0,2*(3*n^2-4),0,(n^2-4)^2,0])));
  if(ellglobalred(E)[1]!=C || ellrootno(E)!=1 || elltors(E)[1]!=if(second,2,4),error("local data"));
  my(B=10^28, pi0=3141592653589793238462643383279/10^30, q=sqrtint(B^2*C));
  my(at=(x,j)->sum(i=0,j,(-1)^i*x^(2*i+1)/(2*i+1)));
  my(pilo=16*at(1/5,25)-4*at(1/239,24),pihi=16*at(1/5,24)-4*at(1/239,25));
  if(!(pi0<pilo && pihi<pi0+1/10^30),error("Machin interval"));
  my(hlo=2*pi0*B/(1+q),hhi=2*(pi0+1/10^30)*B/q);
  my(l=sum(k=0,7,(-hhi)^k/k!),u=sum(k=0,6,(-hlo)^k/k!));
  my(v=floor(B*l),w=ceil(B*u));
  if(!(0<v && w<B && w-v<=3),error("exp enclosure"));
  my(A=ellan(E,N),H=0); forstep(k=N,1,-1,H=(v*H)\B+(B*A[k])\k);
  H=(v*H)\B;
  my(err=4*N/B+2*N*(N+1)*(w-v)/B+2/B);
  \\ Bound the rational power (w/B)^N by repeated squaring with upwards rounding.
  my(t=B,b=w,e=N); while(e>0,if(e%2,t=ceil(t*b/B));b=ceil(b*b/B);e=e\2);
  my(tail=4*t/(B-w));
  print("n=",n," C=",C," M=",N," v=",v," w=",w," sum_milli_floor=",floor(2000*H/B)," tail_milli_ceil=",ceil(1000*tail)," error_milli_ceil=",ceil(1000*err));
  if(2*H/B-err-tail<=0,error("nonvanishing not certified"));
};
cert(23,36180312288,600000);
cert(47,16197248497056,11300000);
cert(89,178554571104,1400000,0);
quit
