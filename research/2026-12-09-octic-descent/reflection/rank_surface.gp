\\ Geometric rank certificate for D(lambda) times the Legendre elliptic curve.
must(ok,msg)=if(!ok,error(msg));
{
trace_sum(p,k)=
  my(z=ffgen(ffinit(p,k),'z),basis=vector(k,j,z^(j-1)),q=p^k,total=0);
  for(j=0,q-1,
    my(t=sum(h=0,k-1,((j\p^h)%p)*basis[h+1]),d=t^2-6*t+1);
    if(d==0,next);
    if(t==0 || t==1,
      total+=if(issquare(-1+0*z),1,-1),
      my(E=ellinit([0,-(t+1),0,t,0],z));
      total+=if(issquare(d),1,-1)*(q+1-ellcard(E));
    );
  );
  return(total);
}
{
for(k=1,2,
  my(p=[5,7][k],s=vector(4,j,trace_sum(p,j)),a=[1,0,0,0,0]);
  for(h=1,4,a[h+1]=sum(j=1,h,s[j]*a[h-j+1])/h);
  my(L=Polrev(a),expected=if(p==5,(1+5*x)^2*(1-6*x+25*x^2),(1-7*x)*(1+7*x)*(1-2*x+49*x^2)));
  must(L==expected,"Frobenius factorization");
  my(t=[6,2][k],dis=t^2-4*p^2);
  must(core(dis)==[-1,-3][k],"discriminant squareclass");
  print("p=",p," trace sums ",s,"; primitive L-polynomial ",factor(L));
  print("  ordinary residual trace ",t,"; geometric discriminant squareclass ",core(dis));
);
}
quit
