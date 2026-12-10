\\ Algebraic check of the operators on the splitting fields for three twists.
\\ The group-law proof giving the same expressions for all n is in octic_selmer.md.
{
for(k=1,3,
  my(n=[1,161,50161][k],d=-3*n,j=Mod(y,y^2+1));
  my(f=x^8-24*n^2*x^4-48*n^4,a=Mod(x,f),w=a^2/d,u=w/(3*w^2/4-1));
  my(X=d*u,Y=d*a);
  if(!polisirreducible(f) || Y^2!=X^3-d^2*X,error("torsion field"));
  my(lam=(1-j)*Y/(2*X),r=(lam*(X-lam^2)-Y)/d);
  my(invlam=-(1+j)*Y/(2*X),ri=(invlam*(X-invlam^2)+Y)/d);
  my(pow=a);
  for(t=1,8,
    pow=subst(lift(pow),x,r);
    if(t==3 && pow!=subst(subst(liftall(r),y,-j),x,a),error("conjugation"));
    if(t==4 && pow!=-a,error("minus identity"));
    if(t==7 && pow!=ri,error("inverse formula"));
    if(t==8 && pow!=a,error("order eight"))
  );
  if(subst(f,x,r)!=0 || subst(f,x,ri)!=0,error("minimal polynomial"));
  print("n=",n," | rho^4=-1; h*rho*h=rho^3; inverse formula agrees")
);
}
quit
