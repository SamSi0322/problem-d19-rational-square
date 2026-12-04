a=223;b=840;h=a^2+2*b^2;m=2*b^2-a^2;E=ellinit([0,2*h,0,m^2,0]);G=[-m,607216066];
r=ellrank(E); t=elltors(E); print("rank bounds ",r[1..2],"; torsion ",t);
if(r[2]!=0 || t[1]!=4 || !ellisoncurve(E,G) || ellmul(E,G,2)!=[0,0],error("rank/torsion"));
if(!(1166^2<m && m<1167^2),error("square interval"));

quit;
