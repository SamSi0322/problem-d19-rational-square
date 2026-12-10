check(flag,msg)=if(!flag,error(msg));
{
for(j=1,3,
  my(row=[[44801,631,71],[95921,497,193],[5484241,3937,1393]][j]);
  my(n=row[1],a=row[2],b=row[3],u=(a-b)/2,v=(a+b)/2,rho=sqrtint((a^2+b^2)/2),E=ellinit([-n^2,0]),rr);
  check(n==a*b && rho^2==u^2+v^2 && v^2-u^2==n,"marked seed");
  check(ellisoncurve(E,[rho^2,2*rho*u*v]),"marked rational point");
  rr=ellrank(E,2);check(rr[1..2]==[2,2],"rank bounds");
  print("n=",n," u=",u," v=",v," rho=",rho," exact rank bounds=",rr[1..2]);
)
}
quit
