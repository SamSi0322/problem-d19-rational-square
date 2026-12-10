n=50161; ps=[103,487]; E=ellinit([-n^2,0]);
P=[727758529/14161,4270884257520/1685159];
Q=[1646270877797503/6553388209,65451054046957156597368/530516435683177];
sf(t)=core(numerator(t)*denominator(t));
{
A=matrix(2,2);D=matdiagonal(vector(2,j,(1-kronecker(-1,ps[j]))/2));
for(j=1,2,k=3-j;A[j,k]=(1-kronecker(ps[k],ps[j]))/2;A[j,j]=A[j,k]);
if(matrank(Mod(A,2))!=1 || matrank(Mod(A+D,2))!=1,error("dyadic bounds"));
Kum=apply(R->apply(sf,[R[1],R[1]-n]),[P,Q]);
tors=Set([[1,1],[-1,-n],[n,2],[-n,-2*n]]);
for(mask=1,3,cl=vector(2,k,sf(if(mask%2,Kum[1][k],1)*if(mask>=2,Kum[2][k],1)));if(setsearch(tors,cl),error("two classes dependent")));
if(ellcard(ellinit(E,61))%27==0,error("unexpected 3 power"));
for(j=1,7,p=[5,7,11,23,61,157,313][j];grp=ellgroup(ellinit(E,p));if(grp[1]%9==0,error("local exponent has factor 9")));
print("Normalized two-descent dimensions at most ",2-matrank(Mod(A,2))," + ",2-matrank(Mod(A+D,2)));
print("Kummer pairs ",Kum," independent modulo rational two-torsion.");
print("No local group exponent at the seven primes is divisible by 9.");
}
quit
