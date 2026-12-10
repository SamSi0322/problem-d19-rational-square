ii=Mod(z,z^2+1); n=161; E=ellinit([-n^2,0]); B=[529*ii,8993*(1-ii)]; Bc=apply(conj,B);
T0=[0,0]; Tp=[n,0]; Tm=[-n,0]; Kp=ellsub(E,Tp,elladd(E,B,Bc)); Km=ellsub(E,Tm,elladd(E,B,Bc));
j(P)=elladd(E,P,T0);
kp(P)=ellsub(E,Kp,P);
km(P)=ellsub(E,Km,P);
t(P)=elladd(E,B,P)[1]/n;
scale(P)=norm(t(P)-ii)/2;
liftfactor(P,e)={my(lam=(P[2]-B[2])/(P[1]-B[1]),v=P[2]+lam*(e-P[1]),c=if(e,2,1),k); if(!issquare(norm((B[1]-e)/n)/c,&k),error("seed")); return(norm(v)/(c*n^2*(P[1]-e)*k))};
{
 cnt=0;
 forstep(k=1,19,2,
   P=ellmul(E,[-63,1176],k);
   forstep(q=0,1,1,
     if(q,P=elladd(E,P,T0));
     l0=liftfactor(P,0); lp=liftfactor(P,n); lm=liftfactor(P,-n);
     if(l0^2!=norm(t(P)) || lp^2!=norm(t(P)-1)/2 || lm^2!=norm(t(P)+1)/2,error("ratio functions"));
     if(scale(j(P))*l0^2!=scale(P) || scale(kp(P))*lp^2!=scale(P) || scale(km(P))*lm^2!=scale(P),error("radical transformations"));
     if(l0*liftfactor(j(P),0)!=-1 || lp*liftfactor(kp(P),n)!=1 || lm*liftfactor(km(P),-n)!=1,error("squares of lifts"));
     if(kp(km(P))!=j(P),error("composition on the base")); cnt++;
   )
 );
 print(cnt," rational evaluations on both real components verified; lifted orders 4,2,2.");
}
quit
