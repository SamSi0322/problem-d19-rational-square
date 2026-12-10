bits(l)=vector(#ps,j,(1-kronecker(ps[j],l))/2);
{
  n=3458321; ps=[1471,2351]; a=2351; b=1471;
  if(vecprod(ps)!=n||factor(n)[,1]~!=ps||n%80!=1||n%16!=1,error("support"));
  if(a*b!=n||!issquare((a^2+b^2)/2,&s),error("marked seed"));
  u=(a-b)/2; v=(a+b)/2;
  if(v^2-u^2!=n||u^2+v^2!=s^2,error("marked equations"));
  if(ellrank(ellinit([-n^2,0]))[1..2]!=[2,2],error("algebraic rank"));
  if(bits(3)!=[0,1]||bits(7)!=bits(3)||bits(11)!=[1,1],error("small-prime rows"));
  if(kronecker(ps[2],ps[1])!=1||kronecker(ps[1],ps[2])!=-1,error("support rows"));
  print("n=",n," primes=",ps," E_n rank interval [2, 2]");
  print("u=",u," v=",v," rho=",s,";  h3=",bits(3)," h7=",bits(7)," h11=",bits(11));
  print("The 3 row forces beta_2=1; the 7 row forces beta_2=0.");
}
quit
