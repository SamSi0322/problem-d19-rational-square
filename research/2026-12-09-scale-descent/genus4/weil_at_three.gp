{
kept=0; hits=0;
for(k=0,3^10-1,
  f=x^10+sum(j=0,9,(k\(3^j)%3)*x^j);
  factors=factormod(f,3);
  if(vecmax(factors[,2])>1,next);
  if(sum(j=1,matsize(factors)[1],poldegree(factors[j,1])%2)>0,next);
  kept++;
  h=hyperellcharpoly(Mod(1,3)*f);
  if(h%(x^2+3)^2==0,hits++);
);
if(kept!=11223||hits!=0,error("genus-four count"));
print("genus 4: squarefree all-even branch polynomials ",kept,"; double supersingular factors ",hits);
f=x^12+x^4+2;
A=factormod(f,3);
if(vecmax(A[,2])!=1||vecsort(vector(matsize(A)[1],j,poldegree(A[j,1])))!=[2,2,8],error("branch degrees"));
h=hyperellcharpoly(Mod(1,3)*f);
if(h%(x^2+3)^2!=0,error("genus-five characteristic polynomial"));
print("genus 5: x^12+x^4+2, branch degrees 2,2,8; Weil polynomial ",h);
}
quit
