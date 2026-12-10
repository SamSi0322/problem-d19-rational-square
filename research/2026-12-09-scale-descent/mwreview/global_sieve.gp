\\ A second implementation using the native PARI elliptic group over each residue field.
require(ok,s)=if(!ok,error(s));
n=50161; E=ellinit([-n^2,0]); a=29767; b=23863;
P=[727758529/14161,4270884257520/1685159];
Q=[1646270877797503/6553388209,65451054046957156597368/530516435683177];
h=sqrtint(a*b/n); s=sqrtint((a^2+b^2)/2);
tors=[[0],[0,0],[n,0],[-n,0]];
red(P,p)=if(#P==1 || valuation(P[1],p)<0,[0],apply(x->Mod(x,p),P));
id(U,p)=if(#U==1,p^2,lift(U[1])+p*lift(U[2]));
cap(U,j)=if(#U==1,[0],[-U[1],j*U[2]]);
binclass(x,p)=if(x==0,0,if(x^((p-1)/2)==1,1,-1));

{
saturation()=
  my(rank=ellrank(E),test=List(),row,pp,qq,ep,pts,divs,u,v,good,tst,witness);
  require(rank[2]==2 && elltors(E)[2]==[2,2],"rank upper or rational torsion");
  for(j=1,2,require(ellisoncurve(E,[P,Q][j]),"invalid generator"));
  for(j=1,3,
   my(l=[2,3,5][j]);
   test=List();
   for(c=0,l,for(k=1,if(l==2,4,1),
     u=if(c==l,0,1);v=if(c==l,1,c);
     listput(test,[u,v,k]);
   ));
   witness=List();
   forprime(p=3,1000,
    if(n%p==0 || p==l,next);
    ep=ellinit([-n^2,0],p);
    if(ellcard(ep)%l!=0,next);
    pts=List([[0]]);
    for(x=0,p-1,
      my(ys=ellordinate(ep,Mod(x,p)));
      for(z=1,#ys,listput(pts,[Mod(x,p),ys[z]]));
    );
    divs=Set(vector(#pts,z,id(ellmul(ep,pts[z],l),p)));
    pp=red(P,p); qq=red(Q,p);
    forstep(k=#test,1,-1,
      row=test[k];
      tst=elladd(ep,elladd(ep,ellmul(ep,pp,row[1]),ellmul(ep,qq,row[2])),red(tors[row[3]],p));
      if(!setsearch(divs,id(tst,p)),listput(witness,[row,p]);listpop(test,k));
    );
    if(#test==0,break);
   );
   require(#test==0,"saturation witnesses missing");
   print("prime ",l,": nondivisibility witnesses [coefficient triple, good prime] = ",Vec(witness));
  );
}

{
profile(p)=
  my(ep=ellinit([-n^2,0],p),pp=red(P,p),qq=red(Q,p),H=List(),S,group=ellgroup(ep),ex=group[1]);
  my(reps=vector(p^2+1),cosets=List(),real=List([[0]]),row,up,vp,success);
  my(j,es,B1,B2,Z,W,U,V,c,leg);
  require(factor(ex)[,1][matsize(factor(ex))[1]]<=5,"unchecked prime in residual image");
  for(i=0,ex-1,for(k=0,ex-1,listput(H,elladd(ep,ellmul(ep,pp,6*i),ellmul(ep,qq,6*k)))));
  H=Set(Vec(H));
  for(x=0,p-1,
    my(ys=ellordinate(ep,Mod(x,p)));
    for(k=1,#ys,listput(real,[Mod(x,p),ys[k]]));
  );
  for(k=1,#real,
    if(reps[id(real[k],p)+1],next);
    S=apply(g->elladd(ep,g,real[k]),H);listput(cosets,S);
    for(z=1,#S,reps[id(S[z],p)+1]=#cosets);
  );
  my(grid=vector(144),allow=matrix(#cosets,#cosets));
  for(i=0,5,for(k=0,5,for(e=1,4,
    row=elladd(ep,elladd(ep,ellmul(ep,pp,i),ellmul(ep,qq,k)),red(tors[e],p));
    grid[1+(e-1)+4*k+24*i]=reps[id(row,p)+1];
  )));
  if(p%4==1,
   j=sqrt(Mod(-1,p)); es=ep;
   B1=if(b%p==0,[0],[Mod(n*a,p)*j/b,Mod(n^2*s*h,p)*(1-j)/b^2]);
   B2=if(b%p==0,[0],[Mod(n*a,p)*(-j)/b,Mod(n^2*s*h,p)*(1+j)/b^2]),
   j=ffgen(Mod(1,p)*(x^2+1),'z); es=ellinit([-n^2,0],j);
   B1=if(b%p==0,[0],[n*a*j/b,n^2*s*h*(1-j)/b^2]);
  );
  for(i=1,#cosets,for(k=1,#cosets,
    success=0;
    for(ii=1,#H,if(success,break);
      row=cosets[i][ii];
      Z=elladd(es,B1,row);
      if(p%4==1,W=elladd(es,B2,row));
      for(kk=1,#H,
        row=cosets[k][kk];
        U=elladd(es,Z,cap(row,j));
        if(p%4==1,
          V=elladd(es,W,cap(row,-j));
          up=if(#U==1,Mod(1,p),U[1]-n*j);
          vp=if(#V==1,Mod(1,p),V[1]+n*j);
          leg=binclass(up*vp/2,p),
          c=if(#U==1,Mod(1,p),(U[1]-n*j)^(p+1));
          leg=binclass(c/Mod(2,p),p)
        );
        if(leg>=0,success=1;break);
      );
    );
    allow[i,k]=success;
  ));
  return([grid,allow,ex,#H]);
}
{
require(s^2==(a^2+b^2)/2 && h^2==a*b/n,"seed parameters");
saturation();
alive=List();
for(i=0,5,for(j=0,5,for(k=0,5,for(l=0,5,for(t=0,3,listput(alive,[i,j,k,l,t]))))));
print("unrestricted coefficient classes ",#alive);
for(r=1,7,
 p=[5,7,11,23,61,157,313][r];data=profile(p);grid=data[1];allow=data[2];
 forstep(k=#alive,1,-1,
   w=alive[k];R=grid[1+w[5]+4*w[2]+24*w[1]];S=grid[1+4*w[4]+24*w[3]];
   if(!allow[R,S],listpop(alive,k));
 );
 print("p=",p," exponent=",data[3]," residual subgroup size=",data[4]," surviving=",#alive);
);
require(#alive==0,"global coefficient classes remain");
}
quit
