require(b,msg)=if(!b,error(msg));
{
  my(forms=[x^4+4,(x^2+1)*((x-1)^2+1),x^4+34*x^2+1]);
  my(models=[[0,0,0,-1,0],[0,0,0,-7,-6],[0,1,0,-24,36]]);
  my(abscissas=[[0],[1/2],[0,1,-1]]);
  for(k=1,3,
    my(f=forms[k], xs=abscissas[k], E=ellminimalmodel(ellinit(ellfromeqn(y^2-f))));
    require(poldegree(gcd(f,deriv(f)))==0 && pollead(f)==1,"smoothness or infinity");
    require(E[1..5]==models[k],"model");
    my(R=ellrank(E),T=elltors(E));
    require(R[1..2]==[0,0] && T[1]==2+2*#xs,"rank or cardinality");
    for(j=1,#xs,my(v=subst(f,x,xs[j]));require(v>0 && issquare(v),"quartic point"));
    print("quartic ",f,"; Jacobian ",E[1..5],"; rank ",R[1..2],"; torsion ",T[2],"; all finite abscissas ",xs);
  );
  require(!issquare(12),"Gaussian-square exception");
  print("At h=1 and -1 the Gaussian discriminants are -12 and 12, neither square in Q(i).");
}
quit
