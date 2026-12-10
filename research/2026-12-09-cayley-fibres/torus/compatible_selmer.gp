sf(u)=core(numerator(u)*denominator(u));
mulcl(v,w)=[sf(v[1]*w[1]),sf(v[2]*w[2])];
{
coverclas(B,rs)=
 my(R=B[1],q=substpol(B[2][1]*y^2,y^2,R),g=vector(3,k,q-rs[k]*R));
 my(s=vector(3,k,sf(pollead(g[k]))));for(k=1,3,if(!issquare(g[k]/s[k]),error("cover squareclass")));
 if(sf(prod(j=1,3,s[j]))!=1,error("cover product"));
 s[1..2];
}
{
getsel(rs)=my(E=ellinit([0,-rs[2]-rs[3],0,rs[2]*rs[3],0]),B=ell2cover(E),H=Set([[1,1]]));
 for(i=1,#B,my(v=coverclas(B[i],rs));H=setunion(H,Set(apply(h->mulcl(h,v),H))));
 if(#H!=2^#B,error("selmer dimension"));H;
}
{
run(z)=my(A=z-2,B=z+2,t=B/A,k=(1+t)/(t-1),d=t*(1+t),q=1/t,c=q*(1+q),n=A*B,L=List(),H);
 my(rs=[[0,n,-n],[0,n,-n],[0,-1,t],[0,-1,q],[0,d,d*(1+t)/2],[0,c,c*(1+q)/2],[0,-t,-t*k^2]]);
 print("z ",z," t ",t," n ",sf(n));
 for(i=1,7,if(i!=2,H=getsel(rs[i])); my(m=if(i%2,A,B),opts=List());for(j=1,#H,my(h=H[j]);
 if(i<=2,m=if(i==1,B,A);if(sf(m*h[1])==sf(z*h[2]),listput(opts,sf(m*h[1]))));
 if(i==3 || i==4,if(h[2]==sf(z*m),listput(opts,sf(m*h[1]))));
 if(i==5 || i==6,if(h[1]==sf(t),listput(opts,sf(m*h[2]))));
 if(i==7,if(sf(-(1+t)*h[1])==sf(-2*t*h[2]),listput(opts,sf(-2*t*h[2]))));
 );my(O=Set(Vec(opts)));L=if(i==1,O,setintersect(L,O));print(i," dim ",logint(#H,2)," allowed ",#O," joint ",L));L;
}
{my(expected=[[-2161677,237],[-11735430,23845830],[-37814052569910,192727969709910],[-14871633,1085520167787206163057]]);for(i=1,4,if(run([7225/948,20449/3480,37173409/12105960,62173225/8498076][i])!=expected[i],error("final joint Selmer classes")));}
quit
