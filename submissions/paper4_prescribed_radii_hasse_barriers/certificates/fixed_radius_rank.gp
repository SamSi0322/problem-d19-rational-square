E=ellinit([0,191^2+49^2,0,(191*49)^2,0]);
r=ellrank(E); T=elltors(E); print("rank bounds ",r[1..2],", torsion ", T);
if(r[2]!=1 || T[2]!=[4,2],error("rank/torsion"));

quit;
