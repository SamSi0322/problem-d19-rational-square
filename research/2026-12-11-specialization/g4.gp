p=x^2+3;
{
n=0;c=0;
for(i=0,3^10-1,
 f=Mod(x^10+Pol(digits(i,3)),3);
 if(subst(f,x,0)==0||subst(f,x,1)==0||subst(f,x,-1)==0||poldegree(gcd(f,f'))>0,next);
 c++;
 a=hyperellcharpoly(f);
 if(a%p^2==0,n++;if(n<=10,print(lift(f)," ",a)))
);
print("total ",n," out of ",c)}
