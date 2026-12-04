\\ Unconditional rank upper bounds and torsion, PARI/GP 2.17 or later.
{for(i=1,5,
  my(n=[48,72,120,168,192][i],h=n^2-1,k=4*h,l=(n^2-5)*h,m=-16*n^2*h^2);
  my(E=ellinit([0,k^2-4*l,0,2*k*m+4*m,m^2]), bounds=ellrank(E), r=[1,2,2,2,1][i]);
  if(bounds[2] != r || elltors(E)[1] != 2 || !ellisoncurve(E,[4*h^2,0]),error("rank/torsion check failed"));
  print(n," rank bounds ",bounds[1..2]," torsion ",elltors(E)[1]);
)}

quit;
