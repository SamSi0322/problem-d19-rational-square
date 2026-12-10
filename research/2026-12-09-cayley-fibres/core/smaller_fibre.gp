\\ One-coordinate Kummer obstruction at the locally soluble fibre z=841/60.
{
my(z=841/60,t=(z+2)/(z-2),c=(1+t)/2,E=ellinit([0,1-t,0,-t,0]));
if(ellrank(E)[2]!=0 || elltors(E)[2]!=[2,2],error("global rank or torsion"));
my(SF=x->core(numerator(x)*denominator(x)));
my(H=Set([1,SF(1+t)]));
if(setsearch(H,SF(c)) || SF(c)!=721,error("marked classes"));
my(h=48,k=55,r=73);
if(h^2+k^2!=r^2 || k^2-h^2!=721,error("triangle"));
print("z=",z," lambda=",t," marked kernel=",SF(z^2-4));
print("L_lambda has rank upper bound zero and torsion invariants [2, 2].");
print("Global classes of x+1: ", H,". Required class: ", SF(c),".");
}
quit
