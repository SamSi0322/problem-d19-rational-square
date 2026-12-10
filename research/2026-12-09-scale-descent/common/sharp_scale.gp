check(b,s)={if(!b,error(s))};
im(P)={if(#P==1,[0],[-P[1],ii*P[2]])};
cm(E,a,b,P)={elladd(E,ellmul(E,P,a),ellmul(E,im(P),b))};
{
ii=Mod(x,x^2+1); n=161; E=ellinit([-n^2,0]); A=[529*ii,8993*(1-ii)];
check(ellisoncurve(E,A)&&conj(A)==im(A),"seed conjugation");
B=cm(E,-1,2,A); Jbase=im(A); check(B==cm(E,2,1,Jbase),"location of B");
check(cm(E,-1,-2,B)==cm(E,2,1,conj(B)),"translated branch compatibility");
P=[-63,1176];check(ellisoncurve(E,P)&&ellorder(E,P)==0,"positive rank");
check(!issquare(n) && isprime(7)&&isprime(23)&&n==7*23 && 7%4==3&&23%4==3,"kernel");
for(k=-3,3,
 R=elladd(E,B,cm(E,1,3,ellmul(E,P,k)));
 t=R[1]/n; cf=norm(t-ii)/2;
 check(t!=ii && issquare(norm(t)) && issquare(norm(t-1)/2) && issquare(norm(t+1)/2),"distance ratios");
 check(cf!=0 && !issquare(cf),"remaining scale");
);
print("n=161; conjugate(seed)=i*seed, branch cosets compatible, base point infinite order.");
print("Seven nonboundary CM-slice points passed all three distance-ratio tests; scales nonsquare.");
}
quit
