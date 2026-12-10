{
my(V=[[-1,1],[-y,y],[-1,y],[-y,1]],M=vector(4,i,my(a=V[i][1],b=V[i][2]);[a*b/x,a*(x-b)/(x-a),b*(x-a)/(x-b)]));
my(Q=List());
for(i=1,3,for(j=1,3,for(k=1,3,for(l=1,3,
 my(p=gcd(gcd(numerator(M[1][i]-M[2][j]),numerator(M[1][i]-M[3][k])),numerator(M[1][i]-M[4][l])));
 if(poldegree(p,x)>0,my(g=p/pollead(p,x));listput(Q,[[i,j,k,l],g]))))));
my(expected=[[[2,2,1,1],x^2-(1+y)*x-y],[[3,3,1,1],x^2+(1+y)*x-y]]);
if(Vec(Q)!=expected,error("Mobius gcd list"));
print("Common nonconstant gcd list ",Vec(Q));
}
quit
