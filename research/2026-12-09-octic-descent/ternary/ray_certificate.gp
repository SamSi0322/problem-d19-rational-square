setrand(1);n=50161;d=-3*n;f=x^8-216*d^2*x^4-3888*d^4;
K=nfinit([f,[2,3,103,487]]);if(Set(Vec(factor(abs(poldisc(f)))[,1]))!=[2,3,103,487] || !polisirreducible(f),error("order input"));b=bnfinit(K,1);q3=idealprimedec(K,3)[1];rayMod=idealpow(K,q3,2);rr=bnrinit(b,rayMod,1);G=rr.gen;uni=Mod(x/3,f);uord=2*3^15;cache=Map();unit=Mod(nfalgtobasis(K,1),9);
if(q3.e!=8 || q3.f!=1 || idealval(K,uni,q3)!=1,error("local parameters"));
mod9(a)=lift(Mod(nfalgtobasis(K,a),9));
pow9(a,h)={my(t=lift(unit));h=h%uord;while(h,if(h%2,t=mod9(nfeltmul(K,t,a)));a=mod9(nfeltmul(K,a,a));h=h\2);t};
factorideal(I)={my(F=idealfactor(K,I),u=idealhnf(K,1));for(j=1,matsize(F)[1],u=idealmul(K,u,idealpow(K,F[j,1],F[j,2])));if(u!=idealhnf(K,I),error("factor identity"));F};
addval(F,h,M)={my(key,old);for(k=1,matsize(F)[1],key=idealhnf(K,F[k,1]);if(!mapisdefined(M,key,&old),old=0);mapput(M,key,old+h*F[k,2]));M};
{
check(pr)=
 my(o=bnrisprincipal(rr,pr,5),e=o[1],al=o[2],a,t,h,V=Map(),loc=lift(unit),val=0,dat);
 for(j=1,matsize(al)[1],
   a=al[j,1];h=al[j,2];
   if(!mapisdefined(cache,a,&dat),
      my(fa=factorideal(a),v=idealval(K,a,q3));t=mod9(nfeltdiv(K,a,nfeltpow(K,uni,v)));
      dat=[fa,v,t];mapput(cache,a,dat));
   V=addval(dat[1],h,V);val+=h*dat[2];loc=mod9(nfeltmul(K,loc,pow9(dat[3],h))));
 for(j=1,#G,V=addval(fG[j],e[j],V));V=addval(factorideal(pr),-1,V);
 if(val || idealval(K,nfalgtobasis(K,loc)-nfalgtobasis(K,1),q3)<2 || vecsum(apply(abs,Mat(V)[,2])),error("ray principal identity"));
 identityCount++;return(e);
}
if(!vecmin(apply(g->idealval(K,g,q3)==0,G)),error("ideal at modulus"));
fG=apply(g->factorideal(g),G);
P=[727758529/14161,4270884257520/1685159];
Q=[1646270877797503/6553388209,65451054046957156597368/530516435683177];
EQ=ellinit([-n^2,0]);if(!ellisoncurve(EQ,P)||!ellisoncurve(EQ,Q),error("global points"));
observed=matrix(2,0); identityCount=0;
ps=[11,23,61,157,313]; J=Mod(x,f); NN=#rr.cyc; MM=matrix(NN,0); IX=matrix(NN,0);
for(k=1,3,pp=[2,103,487][k];for(j=1,#(ds=idealprimedec(K,pp)), MM=matconcat([MM,check(ds[j])])));
print("bad restrictions ",matrank(Mod(MM,3)));
{
for(k=1,5,
 p=ps[k];
 ds=select(pr->pr.f==1,idealprimedec(K,p));
 if(!#ds,next);
 ec=ellinit([-d^2,0],p);
 e=if(p%3==1,1,2);g=ffgen([p,e],'t);eta3=sqrt(-3*g^0);rootUnity=(eta3-1)/2;en=ellinit([-n^2,0],g);
 rd=apply(R->if(denominator(R[1])%p==0,[0],apply(v->v*g^0,R)),[P,Q]);
 vc=vector(#ds); pts=vector(#ds);
 for(j=1,#ds,
    a=Mod(polcoef(liftall(nfmodpr(K,J,ds[j]).pol),0),p)/3;
    z=a^2/d; xx=z/(3*z^2/4-1);
    pts[j]=[d*xx,d*a];
    if(!ellisoncurve(ec,pts[j]) || #ellmul(ec,pts[j],3)!=1,error("3-torsion labelling"));
    pt=[-lift(pts[j][1])*g^0/3,-lift(pts[j][2])*g^0/(3*eta3)];
    if(!ellisoncurve(en,pt)||#ellmul(en,pt,3)!=1,error("untwisting"));
    col=vectorv(2,k,if(#rd[k]==1,0,my(pair=elltatepairing(en,pt,rd[k],3)^((p^e-1)/3));lift(Mod(fflog(pair,rootUnity,3),3)/e)));
    observed=matconcat([observed,col]);
    vc[j]=check(ds[j]); IX=matconcat([IX,vc[j]]);
 );
 for(i=1,#ds,for(j=1,#ds, qq=elladd(ec,pts[i],pts[j]); ab=vc[i]+vc[j];
   if(#qq==2,tt=select(h->pts[h]==qq,[1..#ds]); if(#tt!=1,error("missing sum"));ab-=vc[tt[1]]);
   MM=matconcat([MM,ab])
 ));
 print("p=",p," constraints rank ",matrank(Mod(MM,3)),", current upper bound ",matrank(Mod(matconcat([MM,IX]),3))-matrank(Mod(MM,3)));
)
}
if(matrank(Mod(matconcat([MM,IX]),3))-matrank(Mod(MM,3))!=2,error("final dimension"));
full=Mod(matconcat([MM,IX]),3); witness=Mod(matconcat([matrix(2,matsize(MM)[2]),observed]),3);
if(matrank(witness)!=2 || matrank(matconcat([full~,witness~]))!=matrank(full),error("point image comparison"));
print("Tested prime ideals: ",identityCount,". Two independent point evaluations span the certified image.");
inertia=check(idealhnf(K,1+uni)); ray3=Mod(matconcat([MM,IX,inertia]),3);
if(matrank(ray3)-matrank(Mod(MM,3))!=2,error("good-prime and inertia upper bound"));
seedA=29767;seedB=23863;m0=sqrtint(seedA*seedB/n);r0=sqrtint((seedA^2+seedB^2)/2);
rho0=r0/m0;u0=(seedA-seedB)/(2*m0);v0=(seedA+seedB)/(2*m0);R0=[rho0^2,2*rho0*u0*v0];
if(!ellisoncurve(EQ,R0),error("trace seed"));
digit(R)={my(A=ellmul(EQ,R,4));if(#A==1,0,lift(Mod(-A[1]/(3*A[2]),3)))};
dig=apply(digit,[P,Q,R0]);if(dig[1] || !dig[2] || dig[3],error("formal character"));
print("One principal ideal (1+pi) adds the inertia test; joint dimension remains 2.");
print("Formal trace digits on P,Q,seed are ",dig,".");
print("All ideal identities and local unit identities modulo the square of the prime over 3 verified.");
quit
