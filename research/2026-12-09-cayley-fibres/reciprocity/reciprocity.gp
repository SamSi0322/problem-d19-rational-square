must(b,m)=if(!b,error(m));
{
my(total=0);
for(u=-85,85,for(v=1,85,
 if(u%2==0||v%2||gcd(u,v)!=1,next);
 my(A=u^2+v^2,h=2*u*v,k=u^2-v^2,f=k^2-h^2,n=core(abs(f)),c=sqrtint(abs(f)/n),w=0,base=0);
 my(ps=factor(n*c)[,1]);
 for(j=1,#ps,my(p=ps[j],cp=if(p%16==1||p%16==15,1,-1));
 must(p%8==1||p%8==7,"split prime");must(kronecker(A,p)==cp,"individual conductor character"));
 must(kronecker(A,c)==if(c%16==1||c%16==15,1,-1),"spin");total++));
print("Every conductor-prime and spin formula verified on ",total," primitive signed parameter pairs");
my(n=161,H=[8,37280],K=[15,47889],A=[17,60689],C=[1,2369]);
for(j=1,2,must(gcd(H[j],K[j])==1&&H[j]^2+K[j]^2==A[j]^2&&K[j]^2-H[j]^2==n*C[j]^2,"mark");must(kronecker(A[j],C[j])==1,"spin"));
must(kronecker(2*C[2],17)==-1,"moving prime");
must(A[1]*A[2]-n*C[2]==24^2*1129 && 1129%8==1 && 1129%3==1 && kronecker(1129,7)==1 && kronecker(1129,23)==1,"simultaneous dyadic ternary and kernel");
print("kernel 161: spins +1,+1; symbol at 17 = -1; candidates ",apply(e->A[1]*A[2]+e*n*C[2],[-1,1]));
}
quit
