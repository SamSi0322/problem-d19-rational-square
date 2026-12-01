// Complete character ansatz for regular quadratic tensors on the bidouble cover.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
int p=113; int order=6;
int md(int x){x%=p; return x<0?x+p:x;}
int inv(int x){int r=1; x=md(x); assert(x);for(int n=p-2;n;n>>=1){if(n&1) r=r*x%p;x=x*x%p;}return r;}
// Univariate Laurent polynomials in t.
struct Poly{
 int lo=0; vector<int> v;
 Poly(int c=0,int e=0){if(md(c)){lo=e;v={md(c)};}}
 int val()const{return v.empty()?10000:lo;}
 void trim(){while(!v.empty()&&!v.back())v.pop_back();int j=0;while(j<int(v.size())&&!v[j])j++;if(j){lo+=j;v.erase(v.begin(),v.begin()+j);}}
};
Poly operator+(const Poly&a,const Poly&b){if(a.v.empty())return b;if(b.v.empty())return a;Poly c;c.lo=min(a.lo,b.lo);c.v.resize(max<int>(a.lo+a.v.size(),b.lo+b.v.size())-c.lo);for(int i=0;i<int(a.v.size());i++)c.v[a.lo+i-c.lo]=a.v[i];for(int i=0;i<int(b.v.size());i++){auto &z=c.v[b.lo+i-c.lo];z=(z+b.v[i])%p;}c.trim();return c;}
Poly operator*(const Poly&a,const Poly&b){if(a.v.empty()||b.v.empty())return {};Poly c;c.lo=a.lo+b.lo;c.v.resize(a.v.size()+b.v.size()-1);for(int i=0;i<int(a.v.size());i++)if(a.v[i])for(int j=0;j<int(b.v.size());j++)c.v[i+j]+=a.v[i]*b.v[j];for(auto &x:c.v)x%=p;c.trim();return c;}
Poly pw(Poly a,int n){Poly b=1;while(n){if(n&1)b=b*a;a=a*a;n/=2;}return b;}
int binom(int a,int b){int c=1;for(int j=1;j<=b;j++)c=c*(a+1-j)/j;return c;}
struct Term{int c,l,m;};
using Basis=vector<vector<Term>>;
using Mat=vector<vector<int>>;
void insertrow(Mat& piv,vector<int> v,int &rank){int n=v.size();for(int j=0;j<n;j++){int e=v[j];if(!e)continue;if(piv[j].empty()){int f=inv(e);for(int k=j;k<n;k++)v[k]=v[k]*f%p;piv[j]=v;rank++;return;}for(int k=j;k<n;k++)v[k]=md(v[k]-e*piv[j][k]);}}
struct Ch{Poly u,v,du,dv,pu,pv;int pref;};
struct Space {int e,E,M,dim,rank=0; Basis b; Mat piv;};
void constraints(const Ch& h,Space &g){
 auto [u,v,du,dv,pu,pv,unused]=h;
 Poly ax=u*u+Poly(-inv(4)),ay=v*v+Poly(-inv(4)),qx=u*ax,qy=v*ay,ed=ax*ay,mi=u*v;
 if(qx.v.empty()||qy.v.empty())return;
 int qt=0,rad=0;
 for(int j=0;j<4;j++){
   Poly ux=u+Poly((j%2?-1:1)*inv(2)),vy=v+Poly((j>=2?-1:1)*inv(2)),q=ux*ux+vy*vy;
   if(q.v.empty())return;
   qt+=q.val();rad+=((g.e>>j)&1)*q.val();
 }
 rad+=g.E*ed.val()+g.M*mi.val();
 // Only generic sample rows enter. If specialized orders jump one cannot
 // use the changed threshold; a fixed expected profile is checked below.
 if(rad%2)return;
 int threshold=qx.val()+qy.val()+qt-rad/2;
 Poly factor[3]={qy,pw(ed,1-g.E)*pw(mi,1-g.M),qx};
 Poly cf[3][3]={{du*du,Poly(2)*du*pu,pu*pu},{du*dv,du*pv+dv*pu,pu*pv},{dv*dv,Poly(2)*dv*pv,pv*pv}};
 for(int c=0;c<3;c++)for(int j=0;j<3;j++)cf[c][j]=cf[c][j]*factor[c];
 vector<Poly>up(15),vp(15);up[0]=vp[0]=1; for(int j=1;j<15;j++){up[j]=up[j-1]*u;vp[j]=vp[j-1]*v;}
 map<pair<int,int>,vector<int>> rows;
 for(int k=0;k<g.dim;k++){auto[c,l,m]=g.b[k][0];auto mon=up[l]*vp[m];
 for(int j=0;j<3;j++){if(mon.val()+cf[c][j].val()>=threshold)continue;auto z=mon*cf[c][j];
 for(int l=0;l<int(z.v.size())&&z.lo+l<threshold;l++)if(z.v[l]){
 auto &row=rows[{j,z.lo+l}];if(row.empty())row.resize(g.dim);row[k]=z.v[l];}}}
 for(auto &e:rows)insertrow(g.piv,e.second,g.rank);
}
// Include denominators, character radicals, and transformations in the generic-order test.
vector<int> profile(Ch h){
 auto u=h.u,v=h.v; Poly ax=u*u+Poly(-inv(4)),ay=v*v+Poly(-inv(4));vector<int>r={u.val(),v.val(),ax.val(),ay.val()};
 for(int j=0;j<4;j++){auto ux=u+Poly((j%2?-1:1)*inv(2)),vy=v+Poly((j>=2?-1:1)*inv(2));r.push_back((ux*ux+vy*vy).val());}
 return r;
}
int main(){
 int i=15,a=inv(2);Poly t(1,1),tt(1,2);
 vector<Space>spc;
 for(int e:{0,1,3,9,7,15})for(int E:{0,1})for(int M:{0,1}){
 Space g;g.e=e;g.E=E;g.M=M;
 int s=__builtin_popcount(e)+2*E+M;
 for(int c=0;c<3;c++){int d=(c==1?6+4*E+2*M:9)-s;
 for(int l=0;l<=d;l++)for(int m=0;m+l<=d;m++)g.b.push_back({{c,l,m}});}
 g.dim=g.b.size();g.piv.resize(g.dim);spc.push_back(g);
 }
 // Nonspecial h chosen with analytic generic valuations for the ten charts.
 for(int y=3;y<=15;y++){
 int iy=inv(y);
 vector<Ch> charts={
 {Poly(-a+i*md(y+a))+tt,y,Poly(2,1),0,i,1,0},
 {Poly(-a)+t,Poly(-a)+Poly(y,1),1,y,0,t,0},
 {Poly(1,-1),Poly(y,-1),Poly(-1,-2),Poly(-y,-2),0,Poly(1,-1),0},
 {Poly(1,-2),Poly(i,-2)+Poly(y),Poly(-2,-3),Poly(-2*i,-3),0,1,0},
 {Poly(-a)+tt,y,Poly(2,1),0,0,1,0},
 {tt,y,Poly(2,1),0,0,1,0},
 {t,Poly(y,1),1,y,0,t,0},
 {Poly(a,2),Poly(-a+i*a)+Poly(y,2),t,Poly(2*y,1),0,tt,0},
 {y,Poly(1,-2),0,Poly(-2,-3),1,0,0},
 {t,Poly(iy,-1),1,Poly(-iy,-2),0,Poly(-md(iy*iy),-1),0}};
 vector<vector<int>> expected={
 {0,0,0,0,2,0,0,0},{0,0,1,1,2,0,0,0},{-1,-1,-2,-2,-2,-2,-2,-2},
 {-2,-2,-4,-4,-2,-2,-2,-2},{0,0,2,0,0,0,0,0},{2,0,0,0,0,0,0,0},
 {1,1,0,0,0,0,0,0},{2,0,0,0,2,2,0,0},{0,-2,0,-4,-4,-4,-4,-4},
 {1,-1,0,-2,-2,-2,-2,-2}};
 for(int j=0;j<10;j++){
 auto H=charts[j];if(profile(H)!=expected[j])continue;
 for(int sw:{0,1})for(int su:{-1,1})for(int sv:{-1,1}){
 Ch h=H;if(sw){swap(h.u,h.v);swap(h.du,h.dv);swap(h.pu,h.pv);}
 h.u=Poly(su)*h.u;h.du=Poly(su)*h.du;h.pu=Poly(su)*h.pu;
 h.v=Poly(sv)*h.v;h.dv=Poly(sv)*h.dv;h.pv=Poly(sv)*h.pv;
 for(auto &g:spc)if(g.rank<g.dim)constraints(h,g);
 }}}
 for(auto &g:spc) cout<<g.e<<" "<<g.E<<" "<<g.M<<" "<<g.dim<<" "<<g.rank<<" "<<g.dim-g.rank<<"\n";
}
