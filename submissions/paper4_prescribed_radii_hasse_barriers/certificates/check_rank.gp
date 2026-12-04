a=257; b=360;
F=1+x^2; N=(a-b)^2+(a+b)^2*x^2;
M=ellminimalmodel(ellinit(ellfromeqn(y^2-F*N)));
if(M[1..5]!=[0,-1,0,-4199560000,3497656164352],error("Model mismatch"));
rr=ellrank(M); tt=elltors(M);
if(rr[2]!=0 || tt[1]!=4,error("Group mismatch"));
print("PARI version: ",version());
print("Jacobian: ",M[1..5]); print("ellrank: ",rr); print("elltors: ",tt);
c=a^2+b^2; z=sqrtint(c);
if(z^2==c,error("Unexpected square"));
print(z,"^2 < ",c," < ",z+1,"^2");

quit;
