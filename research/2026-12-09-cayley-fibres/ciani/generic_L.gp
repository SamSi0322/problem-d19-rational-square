L(t)=ellinit([0,1-t,0,-t,0]);
{
audit(A,B,k,claimed,H)=my(F=Set(concat(concat(Vec(factor(A)[,1]),Vec(factor(B)[,1])),Vec(factor(A+B)[,1]))),V=apply(f->subst(f,x,k),F),T=subst(A/B,x,k),R=ellrank(L(T)),tors=elltors(L(T)));
if(F!=Set(claimed),error("irreducible set"));
for(i=1,2^#V-1,my(v=abs(prod(j=1,#V,if(bittest(i,j-1),V[j],1))));if(issquare(v)||issquare(2*v),error("specialization square")));
if(R[2]!=0||tors[2]!=[2,2],error("specialized group"));print(H,", parameter ",k,", factors ",F,", values ",V,", lambda ",T,", rank upper ",R[2],", torsion ",tors[2]);
}
audit(2*x^2-4*x+1,2*x^2-1,7,[2*x^2-4*x+1,2*x^2-1,x,x-1],"base");
for(d=1,2,A=1+2*d*x^2-d^2*x^4;B=-1+2*d*x^2+d^2*x^4;audit(A,B,if(d==1,6,5),[x,-A,B],Str("d=",d)));
