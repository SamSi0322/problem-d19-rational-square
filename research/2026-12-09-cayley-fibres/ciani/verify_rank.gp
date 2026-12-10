e=ellinit([0,3,0,1,0]);
r=ellrank(e); t=elltors(e);
if(r[1]!=0||r[2]!=0,error("rank bounds"));
if(t[1]!=4||t[2]!=[4],error("torsion structure"));
if(ellorder(e,[-1,1])!=4,error("generator"));
print("conductor=",ellglobalred(e)[1],", rank_bounds=",r[1..2],", torsion=",t);
