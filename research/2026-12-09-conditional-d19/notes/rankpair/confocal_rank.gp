{
t='t;s='s;d='d;u='u;v='v;R='R;c=t^2-2;
for(side=0,1,
 z=if(side,-s,s); D=if(side,-d,d);
 D0=c*(t*(z+c/2)/c)-2*(1+z)-(t^2-4)*R;
 S0=2*D+c*(t*(z+c/2)/c)-t^2*R;
 D1=(t-2)*(R-u-1)*(R-v-1);S1=t*if(side,(R-u+1)*(R-v-1),(R-u-1)*(R-v+1));
 for(i=1,2,
  e=[D0-D1,S0-S1][i];
  e=subst(subst(subst(e,v,t-u),d,t*(t-2*u)/2),s,if(side,-1,1)*(R^2+u*(t-u)-t^2/2));
  if(e!=0,error("tangent identity",side,i))
 )
);
V2=2-4*s^2/c; d2=t^2*V2/4;
for(side=0,1,z=if(side,-s,s); R2=((1+z)^2+d2)/2;
 if(d2+(1+z)^2!=2*R2 || 2*d2+c*(t*(z+c/2)/c)^2!=t^2*R2,error("two points"))
);
h=varhigher("eta"); sig=sqrt(1+c*h+c*h^2/2+O(h^3));del=sqrt(1-c*h-c*h^2/2+O(h^3));
if(c*(1+h)-2*sig-(t^2-4)!=c*(t^2-4)*h^2/4+O(h^3),error("Ldelta"));
if(2*del+c*(1+h)-t^2!=-c*t^2*h^2/4+O(h^3),error("Lsigma"));
print("Verified two confocal lifts, four tangent factorizations, two axial leading coefficients");
}
{
t=47/33;c=t^2-2;vals=[t,c,t-2,t+2];pr=[47,31,19,113];
for(i=1,4,for(j=1,4,if(valuation(vals[j],pr[i])%2!=(i==j),error("specialization"))));
E=ellinit([0,-(4+t^2)*c,0,4*t^2*c^2,0]);
if(ellrank(E)[2]!=1,error("generic rank upper"));
print("Gušić–Tadić specialization valuations verified; numerical rank upper one");
}
{
 t='t;h='h;c=t^2-2;z='z;v='v;
 L=(c*h-(t^2-4))^2-2*(c*h^2-(t^2-4));
 M=(c*h-t^2)^2-2*(t^2-c*h^2);
 if(L!=c*(t^2-4)*(h-1)^2 || M!=c*t^2*(h-1)^2,error("conic conjugates"));
 a=z*(z+1);b=-4*c*z;d=c*(t^2-4)+c*t^2*z;
 F=-4*c*t^2*z*(z-1)*(z-(t^2-4)/t^2);
 if(b^2-4*a*d!=F,error("discriminant"));
 x=c*t^2*(1-z);if(x*(x-4*c)*(x-c*t^2)!=(c*t^2/2)^2*F,error("direct descent map"));
 print("Independent ordinary elliptic two-descent map identities verified");
}
quit
