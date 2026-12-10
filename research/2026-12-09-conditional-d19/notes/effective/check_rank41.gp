n = 41;
E = ellinit([0,0,0,-n^2,0]);
bounds = ellrank(E)[1..2];
if(bounds != [2,2], error("rank not certified as two"));
print("PARI ellrank bounds for E_41 over Q: ", bounds);
