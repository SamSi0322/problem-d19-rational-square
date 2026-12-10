{
my(j=6,m=j^2+1,l=2*j,z=(m^2-l^2)/(m*l),n=core((m*l)^2*(z^2-4)),E=ellinit([-n^2,0]),T=elltors(E));
my(V=[[2289169,3291682800],[4991685697/5041,245068241521536/357911]]);
if(n!=712081 || T[2]!=[2,2],error("kernel or torsion"));
my(H=Set([[1,1]]),rs=[0,n,-n]);
for(i=1,4,my(P=concat(T[3],V)[i],X=P[1]);
 if(!ellisoncurve(E,P),error("point"));
 my(k=vector(2,j,if(X==rs[j],core(prod(a=1,3,if(a==j,1,rs[j]-rs[a]))),core(numerator(X-rs[j])*denominator(X-rs[j])))));
 H=setunion(H,Set(apply(v->[core(v[1]*k[1]),core(v[2]*k[2])],H))));
if(#H!=16 || ellrank(E,0,V)[2]!=2,error("rank bounds"));
print("j=",j," z=",z," n=",n," two explicit points ",V);
print("Full 2-torsion and both points span ",#H," classes. Algebraic rank upper bound 2.");
}
quit
