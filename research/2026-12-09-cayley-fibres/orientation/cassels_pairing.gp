\\ Direct two-cover and Cassels pairing certificate. No analytic rank calculation.
D=375130;n=161;k=2330;check(b,s)=if(!b,error(s));
sym(a,b,p)=hilbert(a,b,p);
{
check(D==n*k && D==2*5*7*23*233,"parameter");
a=1/4;b=80/233;m=10161/233^2;check(m-2*a*b==(29/233)^2 && m+2*a*b==161*(11/233)^2,"induced Kummer classes");
check((2*n*a*b)*(233/2)^2==D,"cross twist");
for(j=1,2,p=[5,233][j];check(kronecker(n,p)==1,"boundary local point"));
for(j=1,2,p=[7,23][j];check(kronecker(-k,p)==1 && kronecker(2,p)==1,"local w=0 point"));
check(10161%8==1 && 10161-29^2==k*2^2 && 1771^2==n*(10161+k*2^2),"dyadic point");
for(j=1,3,p=[5,7,233][j];check(kronecker(46,p)==1,"Selmer companion trivial"));
check(kronecker(D/46,23)==1 && kronecker(2,23)==1,"Selmer companion at 23");
check(valuation(-3*(9-D^2),2)==0 && (-3*(9-D^2))%8==1,"point at x=-3");
check((3*D/46)%8==1 && (D/2*(D+3))%8==1,"companion times torsion at 2");
check(1771^2==n*(29^2+2*k*2^2),"first tangent");
check((10161-7^2)%32==0 && ((10161-7^2)/16)%2==0,"choose dyadic root");
v=29;w=-1771;t=2;L=11*w-29*v-9320*t;
check(valuation(L,2)==1 && L/2%8==7 && ((7-v)/2)%8==5 && sym(46,3,2)==1,"dyadic evaluation");
check((4^2+k)%23==0 && ((-3)^2+2*k)%23==0,"23-adic lifts");
Fmod=lift(Mod((4+3)*(29*3-9320),23));check(Fmod==22 && sym(46,Fmod,23)==-1,"23 evaluation");
p=23;aa=23;bb=11;ss=5;vv=2*ss^4-(1+aa^2)*(1+bb^2)*ss^2+aa^2*(1-bb^2)^2+bb^2*(1-aa^2)^2;
check(vv%p==0 && (2*ss*(4*ss^2-(1+aa^2)*(1+bb^2)))%p==10 && kronecker(2,p)==1 && kronecker(1+aa^2*bb^2-ss^2,p)==-1,"counterexample to local companion rule");
print("Everywhere locally soluble covers: (161,161,1) and (46,1,46).");
print("At 2 the tangent product has squareclass 3, Hilbert symbol +1.");
print("At 23 the tangent product is 22 mod 23, Hilbert symbol -1.");
print("The product of the Cassels local symbols is -1.");
}
quit
