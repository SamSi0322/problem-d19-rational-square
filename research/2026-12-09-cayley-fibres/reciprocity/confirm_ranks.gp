L(l)=ellinit([0,1-l,0,-l,0]);
D(l)=l*(1+l);
M(l)=ellinit([0,-D(l)*(1+(1+l)/2),0,D(l)^2*(1+l)/2,0]);
N(l)=ellinit([0,l*(1+((l+1)/(l-1))^2),0,l^2*((l+1)/(l-1))^2,0]);
{for(j=1,2,l=[61385329/12961489,79169377/45177073][j];n=numerator(l)*denominator(l);if(!issquarefree(n),error("kernel"));v=[ellinit([-n^2,0]),L(l),L(1/l),M(l),M(1/l),N(l)];print("lambda ",l);for(k=1,6,e=v[k];if(k==4||k==5,t=if(k==4,l,1/l);s=sqrt((1+t*t)/2);s=sqrtint(numerator((1+t*t)/2))/sqrtint(denominator((1+t*t)/2));P=[t^2,t^2*s];if(!ellisoncurve(e,P)||ellorder(e,P)!=0,error("involution point"));R=ellrank(e,0,[P]),R=ellrank(e,0));for(i=1,#R[4],if(!ellisoncurve(e,R[4][i]),error("point")));print(k,": interval ",R[1..2],", points ",#R[4],", rootnumber ",ellrootno(e))));}
quit
