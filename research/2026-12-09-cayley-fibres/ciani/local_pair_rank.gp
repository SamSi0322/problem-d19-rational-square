D(t)=t*(1+t);
M(t)=ellinit([0,-D(t)*(1+(1+t)/2),0,D(t)^2*(1+t)/2,0]);
L(t)=ellinit([0,1-t,0,-t,0]);
N(t)=ellinit([0,t*(1+((t+1)/(t-1))^2),0,t^2*((t+1)/(t-1))^2,0]);
{my(t=27409/13489,r=21601/13489,n=core(numerator(t)*denominator(t)));for(j=1,2,my(u=if(j==1,t,1/t),v=if(j==1,r,r/t),P=[u^2,u^2*v]);if(!ellisoncurve(M(u),P)||ellorder(M(u),P)!=0,error("nontorsion check"));print("infinite order on M(",u,")"));my(E=ellinit([-n^2,0]),G=[466603201,6148726378080]);if(!ellisoncurve(E,G)||ellorder(E,G)!=0,error("congruent point"));my(r1=ellrank(E)[1..3],r2=ellrank(ellminimalmodel(L(t)))[1..2],r3=ellrank(ellminimalmodel(N(t)))[1..2]);if(r1!=[2,2,2]||r2!=[0,0]||r3!=[0,0],error("rank"));print("n=",n," E_n PARI fields (one generator verified) ",r1,", L_lambda ",r2,", N_lambda ",r3);}
