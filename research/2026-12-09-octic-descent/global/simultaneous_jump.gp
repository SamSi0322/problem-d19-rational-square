\\ Two distinct rank-jumping reflection quotients at a genuinely mixed marked point.
must(ok,msg)=if(!ok,error(msg));
ii=Mod(z,z^2+1); En=ellinit([-161^2,0]);
iconj(P)=apply(c->subst(lift(c),z,-ii),P);
cm(P)=[-P[1],ii*P[2]];
qsqrt(q)={my(b);must(issquare(q,&b),"positive square required");abs(b)};
mark(U)={my(a=polcoef(lift(U[1]),0,z));qsqrt((a-161)/2)/(qsqrt(a)+qsqrt((a+161)/2))};
{
my(B=[529*ii,8993*(ii-1)],V=[-63,1176],W=elladd(En,elladd(En,B,V),cm(V)));
must(ellisoncurve(En,W),"mixed point");
my(M=elladd(En,W,iconj(W)),N=cm(ellsub(En,W,iconj(W))),pars=[mark(M),mark(N)]);
must(pars==[8/25,80/233],"two trace parameters");
my(scale=polcoef(lift((W[1]/161-ii)*subst(lift(W[1]/161-ii),z,-ii)/2),0,z));
must(scale==29*(1360/6329)^2 && !issquare(scale),"scale");
for(j=1,2,
 my(p=pars[j],J=ellinit([0,161*(1+p^2),0,161^2*p^2,0]));
 my(Vj=if(j==1,[-1449/25,311052/625],[-1610000/68121,509243966000/4142642373]));
 must(ellisoncurve(J,Vj) && Vj[2]!=0 && elltors(J)[2]==[2,2],"nontorsion rank witness");
 my(r=ellrank(J,1)[1..2]);
 must(r==if(j==1,[2,2],[1,1]),"exact rank");
 print("m=",p,"  exact rank=",r[1],"  nontorsion point=",Vj);
);
print("Distinct trace parameters, normalized scale=",scale," = 29*(1360/6329)^2");
}
quit
