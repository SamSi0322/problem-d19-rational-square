m=[[0,0,0,-1,0],[0,0,0,-7,-6],[0,2,0,9,0]];
for(i=1,3,E=ellinit(m[i]);v=ellrank(E);T=elltors(E);if(v[1] || v[2],error("rank not zero"));if(T[1]!=[4,4,2][i],error("torsion error"));print(m[i], " ", v, " ", T))
