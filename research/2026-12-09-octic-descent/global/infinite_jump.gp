\\ Infinitely many marked reflection rank jumps; polynomial certificate.
must(ok,msg)=if(!ok,error(msg));
{
my(A=t^2-2*t-1,B=t^2+2*t-1,D=A*B,W2=2*t*(2*t-1)*A,c=2*t-1);
must((1-t^2)^2-4*t^2==D && (1+t^2)^2==(1-t^2)^2+4*t^2,"marks");
must((D*c)*(D*c+D)*(D*c+D*t^2)==D^2*B^2*W2,"rank-jump witness");
must(4*W2/t^4==(2/t)^3-20*(2/t)+16,"elliptic parameter");
must(gcd(B,W2)==1 && gcd(B,deriv(B,t))==1,"four unramified simple zeros");
my(E=ellinit([-20,16]),G=[-3,7]);
must(ellisoncurve(E,G) && ellmul(E,G,2)[1]==25/4,"infinite parameter order");
print("Marked degree-four kernel and reflection point identities verified.");
print("Parameter curve Y^2=X^3-20X+16; G=(-3,7); x(2G)=25/4.");
print("The second quadratic factor has two simple zeros, each split geometrically on the parameter cover.");
}
quit
