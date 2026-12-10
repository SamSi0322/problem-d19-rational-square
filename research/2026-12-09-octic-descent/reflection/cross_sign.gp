\\ Two rational marked traces whose required signs differ at 2 and 3.
islocalsquare(v,p)={my(k=valuation(v,p));if(k%2,return(0));lift(Mod(v/p^k,if(p==2,8,3)))==1};
{
my(n=161,A=[30255268049,9773937280,28633047249]/2121059071,B=[60689,37280,47889]/2369);
for(j=1,2,my(t=if(j==1,A,B));if(t[1]^2!=t[2]^2+t[3]^2 || t[3]^2-t[2]^2!=n,error("marked triple")));
my(c=A[1]*B[1]/n,D=(A[1]+A[3])*(B[1]+B[3]),v=[(n*c+n)/D,(n*c-n)/D]);
my(two=apply(x->islocalsquare(x,2),v),three=apply(x->islocalsquare(x,3),v));
if(two!=[1,0] || three!=[0,1] || lift(Mod(c,12))!=7,error("sign profile"));
print("n=161; product of marked hypotenuses divided by n is 7 mod 12.");
print("Local square indicators ordered (+,-): at 2 ",two,", at 3 ",three,".");
}
quit
