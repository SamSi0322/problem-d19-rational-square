\\ Conditional sharpness uses no unproved computational input. These are exact examples.
sqf(x)=core(abs(x));
square(x)=if(x<0,0,issquare(numerator(x)) && issquare(denominator(x)));
locsquare(x,p)={my(v=valuation(x,p));if(v%2,return(0));if(p==2,return(lift(Mod(x/2^v,8))==1));return(kronecker(lift(Mod(x/p^v,p)),p)==1);}
{
  E0=ellinit([0,0,0,9,0]);T0=[4,10];
  if(!ellisoncurve(E0,T0)||ellmul(E0,T0,2)[1]!=49/400||ellorder(E0,T0)!=0,error("denominator-3 seed"));
  print("Fixed denominator class 3: (4,10) has order infinite; x(2P)=49/400");
  xseed=ellmul(E0,T0,2)[1]/3;a=numerator(xseed);b=denominator(xseed);h=1201;
  if([a,b]!=[49,1200] || a^2+b^2!=h^2 || sqf(b)!=3 || gcd(a,b)!=1,error("seed"));
  s=h/(a-b); w=b/(a-b); v0=a/(a-b);
  aa=a/h; bb=-b/h; sig=aa+bb; delta=aa-bb; q=delta^2;
  f=ellinit([0,-sig^2,0,-q^2,sig^2*q^2]);
  y0=2*w*v0;
  x0=2*(y0+s^2-sig*s)+sig^2;
  P=[x0,2*x0*s-sig*x0-sig*q];G=[0,sig*q];
  if(!ellisoncurve(f,P)||!ellisoncurve(f,G)||ellorder(f,G)!=0,error("elliptic seed"));
  S=[2,3,5];
  fB=((a/b)-1)^2+1;
  if(square(fB)||!vecprod(vector(#S,j,locsquare(fB,S[j]))),error("seed fourth-square distinction"));
  print("Three-distance seed (a,b,h) = ",[a,b,h],"; missing distance is locally square at ",S);
  print("k   height of s in bits   labels B,D   squareclass(L)   fourth square tests at 2,3");
  for(k=0,8,
    U=elladd(f,P,ellmul(f,G,2*k));
    if(#U!=2 || U[1]==0,error("unexpected chart at ",k));
    s=(U[2]+sig*U[1]+sig*q)/(2*U[1]);
    kappa=(a+I*b)/h;
    z=(1+I)*kappa*s/(kappa*s-1);xf=real(z);yf=imag(z);
    sq=[xf^2+yf^2,(xf-1)^2+yf^2,(xf-1)^2+(yf-1)^2,xf^2+(yf-1)^2];
    if(!square(sq[1])||!square(sq[3])||!square(sq[4]),error("three squares at ",k));
    if(sq[3]!=2/(s^2-2*aa*s+1) || sq[4]!=(s^2-2*bb*s+1)/(s^2-2*aa*s+1),error("map identity"));
    L=lcm(denominator(xf),denominator(yf));x=L*xf;y=L*yf;
    mB=sqf(gcd(x-L,y));mD=sqf(gcd(x,y-L));
    if(k<=4 || k==8,print(k,"   ",logint(max(abs(numerator(s)),denominator(s)),2)+1,"   ",[mB,mD],"   ",sqf(L),"   ",[locsquare(sq[2],2),locsquare(sq[2],3)]));
  );
}
quit
