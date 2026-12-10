{
 t=23/16;c=t^2-2;W=ellinit([0,-(4+t^2)*c,0,4*t^2*c^2,0]);H=[2*c,2*c^2];
 if(ellrank(W)[2]!=1||ellorder(W,H)!=0||elltors(W)[2]!=[2,2],error("global rank and torsion"));
 p=89;E=ellinit(W,p);h=Mod(1,p)*H;tt=Mod(t,p);cc=Mod(c,p);points=List([[0]]);
 for(x=0,p-1,ys=ellordinate(E,Mod(x,p));for(j=1,#ys,listput(points,[Mod(x,p),ys[j]])));
 four=Set(apply(P->ellmul(E,P,4),Vec(points)));
 if(#points!=96 || #four!=6,error("finite group size"));
 vals=List();
 forstep(k=1,3,2,for(j=1,#four,Q=elladd(E,ellmul(E,h,k),four[j]);listput(vals,if(#Q==1,-1,lift(Q[1])))));
 allowed=Set(Vec(vals));if(allowed!=[5,21,57],error("cosets"));
 pairs=List();
 for(s=0,p-1,
  V=2-4*s^2/cc;A=V+tt^2+4*s;C=V+tt^2-4*s;
  if(issquare(V)&&issquare(A)&&issquare(C),
   if(!V && (!A||!C),error("common zero"));
   listput(pairs,[if(A,lift(2*cc*tt^2*V/A),-1),if(C,lift(2*cc*tt^2*V/C),-1)]))
 );
 if(issquare(-cc),z=lift(2*cc*tt^2);listput(pairs,[z,z]));
 pairs=Set(Vec(pairs));if(#pairs!=14,error("pair count"));
 for(i=1,#pairs,if(setsearch(allowed,pairs[i][1])&&setsearch(allowed,pairs[i][2]),error("surviving pair")));
 print("rank one, torsion (2,2), allowed abscissas ",allowed,", eligible pairs ",#pairs,", survivors zero")
}
quit
