a=3871;b=3960;h=a^2+2*b^2;m=2*b^2-a^2;l=a+b;k=b-a;
E=ellinit([0,2*h,0,m^2,0]);D=ellinit([0,l^2+k^2,0,(l*k)^2,0]);
rd=ellrank(E);ra=ellrank(D);print("diagonal ",rd," torsion ",elltors(E)); print("adjacent ",ra," torsion ",elltors(D));
if(rd[1..2]!=[2,2] || ra[1..2]!=[2,2],error("two rank certificates"));
P=[-3961^2,2*b*3961*a];if(!ellisoncurve(E,P)||ellorder(E,P)!=0,error("diagonal nontorsion point"));
t=elltors(D); if(t[2]!=[4,2] || elltors(E)[2]!=[4],error("torsion structures"));
T=[-696959,5395856578];S=[-7921,0];if(!ellisoncurve(D,T)||!ellisoncurve(D,S)||ellorder(D,T)!=4||ellorder(D,S)!=2||ellmul(D,T,2)==S,error("torsion basis"));

quit;
