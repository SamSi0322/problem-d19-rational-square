sf(x)=core(numerator(x)*denominator(x));
L(t)=ellinit([0,1-t,0,-t,0]);
{
sets(t,Q)=my(E=L(t),rt=[0,-1,t],g=[[0,0],[-1,0],Q],K=Set([[1,1]]),cs=sf((1+t)/2));for(i=1,3,my(P=g[i],x=P[1],v=vector(2,j,if(x!=rt[j],sf(x-rt[j]),sf(prod(k=1,3,if(k==j,1,x-rt[k]))))));K=setunion(K,Set(apply(h->[sf(h[1]*v[1]),sf(h[2]*v[2])],K))));if(#K!=8||ellrank(E)[1..2]!=[1,1],error("full image"));Set(apply(h->h[1],select(h->h[2]==cs,K)));
}
{my(t=103/7,a=sets(t,[-3549456/3568321,-1937383140/6740558369]),b=sets(1/t,[-526977936/580279921,-3988733897940/13978363016969]));print(a," ",b);my(z=55/24,A=z-2,B=z+2);print("joint ",setintersect(Set(apply(x->sf(x*A),a)),Set(apply(x->sf(x*B),b))));}
{my(t=119/41,z=160/39,A=z-2,B=z+2,Q=[-4284/6929,-82110/90077],R=[-89813529/538100809,-3328747727760/12482324466373]);if(!ellisoncurve(L(t),Q)||!ellisoncurve(L(1/t),R),error("L coordinates"));if(sf(Q[1]+1)!=sf((1+t)/2)||sf(R[1]+1)!=sf((1+1/t)/2),error("mark"));if(sf(Q[1]*A)!=sf(R[1]*B),error("link"));print("t=119/41 compatible L marks with common [w] ",sf(Q[1]*A));}
