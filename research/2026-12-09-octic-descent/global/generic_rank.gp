\\ Rational generic rank on y^2=x^3-(4-eta^2)^2*x over the marked elliptic base.
must(ok,msg)=if(!ok,error(msg));

s= 's;
N=-(s^2-2*s-1)*(s^2+2*s-1);
d=-2*(s^2-1)*(3*s^2-2*s-3);
must(subst(4-t^2,t,s-1/s)*s^2==N,"kernel identity");
must(subst(-2*t*(3*t-2),t,s-1/s)*s^2==d,"base identity");
must((s+1/s)^2==(s-1/s)^2+4,"first quadratic character");
sextic=(16-x^4)*(-2*x*(3*x-2));
must(poldegree(gcd(Mod(1,7)*sextic,Mod(1,7)*deriv(sextic)))==0,"good reduction at 7");
L=hyperellcharpoly(Mod(1,7)*sextic);
E=ellinit([-1,0],7);
Le=x^2-ellap(E)*x+7;
must(L==x^4-2*x^3-2*x^2-14*x+49 && Le==x^2+7 && gcd(L,Le)==1,"Frobenius");
print("The four character factors have degrees 2, 4, 4, 6.");
print("At p=7 the genus-two characteristic polynomial is ",L," and E_1 has ",Le,"; their gcd is 1.");
quit
