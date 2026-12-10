sf(u)=core(numerator(u)*denominator(u));
prodcl(a,b)=[sf(a[1]*b[1]),sf(a[2]*b[2])];
{kummer(P,roots)=if(#P==1,return([1,1]));my(x=P[1]);vector(2,j,if(x==roots[j],sf(prod(k=1,3,if(k==j,1,x-roots[k]))),sf(x-roots[j])));}
{
my(t=9121/5329,n=9121,rt=1/t,k=(1+t)/(t-1),rho=7369/71,u=2040/71,v=7081/71);
if(v^2-u^2!=n||u^2+v^2!=rho^2,error("marked kernel"));
my(roots=[[0,n,-n],[0,-1,t],[0,-1,rt],[0,t*(1+t),t*(1+t)^2/2],[0,rt*(1+rt),rt*(1+rt)^2/2],[0,-t,-t*k^2]]);
my(wit=[
 [[-4626783/8464,165758689551/778688],[54302161/5041,212893947120/357911]],
 [[-63/73,2940/5329]],
 [[4176744873892/4698879903,236529924717024290/8923172935797]],
 [[104401250/28398241,33650610900000/11047398519097],[2185562500/28398241,6928505128187500/11047398519097]],
 [[8356331709738169369/6801911221023632196,79748640359452082748284123/185748455347387908483589704]],
 [[-82441836685293350088255322445292268147859973025/41304460653664903689979819739404784016106619304,1316607049563323205036423288987384484213519116575983674015386158730982725/365522907751137271318585108716518668700368751617237851399524370127073088]]]);
my(lower=List());
for(j=1,6,my(rs=roots[j],E=ellinit([0,-rs[2]-rs[3],0,rs[2]*rs[3],0]),G=wit[j],H=Set([[1,1]]),T=elltors(E));
 for(i=1,#G,if(!ellisoncurve(E,G[i])||ellorder(E,G[i])!=0,error("invalid witness")));
 my(full=concat(T[3],G));
 for(i=1,#full,my(p=kummer(full[i],rs));H=setunion(H,Set(apply(a->prodcl(a,p),H))));
 if(#G>1 && #H!=2^(2+#G),error("independence of explicit witnesses"));
 my(rk=ellrank(E,0,G)[1..2]);listput(lower,#G);
 print("factor ",j," on-curve infinite-order points ",G," rank interval ",rk," explicit witnesses plus all torsion span size ",#H));
 my(actual=Vec(lower));
 if(actual!=[2,1,1,2,1,1] || [2,1,1,2,2,1]*actual~!=13,error("rank bound"));
 print("marked kernel data ",[rho,u,v]);
 print("jacobian rank >= 13");
}
quit
