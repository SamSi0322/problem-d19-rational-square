// Reconstruct the two submitted Sym^6 constraint spaces modulo 1009.
// Compile with c++ -O3 -std=c++17 and pipe stdout to projective_fiber.py.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
int p=1009; int order=6;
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
Basis basis(int su){Basis b;
 if(order==4){
  for(int l=0;l<=9;l++)for(int m=0;m+l<=9;m++) b.push_back({{0,2*l,2*m},{4,2*m,2*l}});
  for(int l=0;l<=7;l++)for(int m=0;m+l<=7;m++) b.push_back({{1,2*l,2*m+1},{3,2*m+1,2*l}});
  for(int l=0;l<=8;l++)for(int m=l;m+l<=8;m++){vector<Term> v={{2,2*l+1,2*m+1}};if(l!=m)v.push_back({2,2*m+1,2*l+1});b.push_back(v);}return b;
 }
 for(int c=0;c<4;c++){int deg=(c%2==0)?27:24;for(int j=0;j<=deg;j++)for(int k=(c==3?j:0);k+j<=deg;k++){int jp=c<2?1-su:su,kp=(c==0||c==3)?su:1-su;if(j%2!=jp||k%2!=kp)continue;vector<Term> v={{c,j,k}};if(c!=3||j!=k)v.push_back({order-c,k,j});b.push_back(v);}}return b;}
using Mat=vector<vector<int>>;
void insertrow(Mat& piv,vector<int> v,int &rank){int n=v.size();for(int j=0;j<n;j++){int e=v[j];if(!e)continue;if(piv[j].empty()){int f=inv(e);for(int k=j;k<n;k++)v[k]=v[k]*f%p;piv[j]=v;rank++;return;}for(int k=j;k<n;k++)v[k]=md(v[k]-e*piv[j][k]);}}
struct Ch{Poly u,v,du,dv,pu,pv;int pref;};
void constraints(Ch h,const Basis& b,Mat& piv,int& rank){auto [u,v,du,dv,pu,pv,pref]=h;Poly Qx=u*(u*u+Poly(-inv(4))),Qy=v*(v*v+Poly(-inv(4)));assert(!Qx.v.empty()&&!Qy.v.empty());int threshold=(order/2)*(Qx.val()+Qy.val())-pref*order/6;
 int xt[7]={0,1,1,2,2,3,3},yt[7]={3,3,2,2,1,1,0};
 vector<Poly> up(28),vp(28);up[0]=vp[0]=1;for(int i=1;i<=27;i++){up[i]=up[i-1]*u;vp[i]=vp[i-1]*v;}
 if(order==4){int x4[5]={0,1,1,2,2},y4[5]={2,2,1,1,0};copy(x4,x4+5,xt);copy(y4,y4+5,yt);}
 Poly coeff[7][7];for(int c=0;c<=order;c++){Poly mult=pw(Qx,xt[c])*pw(Qy,yt[c]);for(int i=0;i<=order-c;i++)for(int j=0;j<=c;j++){Poly term=Poly(binom(order-c,i)*binom(c,j))*pw(du,order-c-i)*pw(pu,i)*pw(dv,c-j)*pw(pv,j);coeff[c][i+j]=coeff[c][i+j]+term*mult;}}
 map<pair<int,int>,vector<int>> rows;int n=b.size();for(int k=0;k<n;k++)for(auto [c,l,m]:b[k]){auto mon=up[l]*vp[m];for(int j=0;j<=order;j++){if(mon.val()+coeff[c][j].val()>=threshold)continue;auto z=mon*coeff[c][j];for(int q=0;q<int(z.v.size())&&z.lo+q<threshold;q++)if(z.v[q]){auto &row=rows[{j,z.lo+q}];if(row.empty())row.resize(n);row[k]=(row[k]+z.v[q])%p;}}}
 for(auto &e:rows)insertrow(piv,e.second,rank);
}
void compute(int su,int d){
 Basis b=basis(su);int n=b.size(),rank=0;Mat piv(n);int i=1;while(i*i%p!=p-1)i++;int a=inv(2),last=0;Poly t(1,1),tt(1,2);
 // All charts are those of verify_v16.m lines 372-384, with monomial common denominator cleared.
 for(int y=3;y<=83 && rank<n-d;y++){int iy=inv(y);last=y;
 vector<Ch> cs;
 for(int sg:{-1,1}){int I=md(sg*i);
 cs.push_back({Poly(-a+I*md(y+a))+tt,y,Poly(2,1),0,I,1,-6});
 cs.push_back({Poly(1,-2),Poly(I,-2)+Poly(y),Poly(-2,-3),Poly(-2*I,-3),0,1,24});
 cs.push_back({Poly(a,2),Poly(-a+I*a)+Poly(y,2),t,Poly(2*y,1),0,tt,-12});
 cs.push_back({Poly(-a)+tt,Poly(-a+I)+Poly(y,2),Poly(2,1),Poly(2*y,1),0,tt,-6});
 }
 cs.push_back({Poly(-a)+t,Poly(-a)+Poly(y,1),1,y,0,t,-6});
 cs.push_back({Poly(1,-1),Poly(y,-1),Poly(-1,-2),Poly(-y,-2),0,Poly(1,-1),24});
 cs.push_back({t,Poly(y,1),1,y,0,t,0});
 cs.push_back({tt,y,Poly(2,1),0,0,1,0});
 cs.push_back({Poly(-a)+tt,y,Poly(2,1),0,0,1,0});
 cs.push_back({y,Poly(1,-2),0,Poly(-2,-3),1,0,48});
 cs.push_back({t,Poly(iy,-1),1,Poly(-iy,-2),0,Poly(-md(iy*iy),-1),24});
 // Avoid exceptional specializations by using only even generic residues y=3.. ; reject if any leading order changes.
 if(md(y*y+1)==0||md(y*(y*y-inv(4)))==0) continue;
 for(int j=0;j<int(cs.size());j++){
 if(j%4==0&&j<8){int I=(j==0?-i:i);int x=md(-a+I*md(y+a));if(!md(x*(md(x*x)-inv(4))))continue;}
 constraints(cs[j],b,piv,rank);
 }
 assert(rank<=n-d);
 }
 cerr<<"basis "<<su<<": "<<n<<" columns, "<<rank<<" pivots, parameter through "<<last<<"\n";assert(n-rank==d);
 for(int f=0;f<n;f++)if(piv[f].empty()){vector<int> v(n);v[f]=1;for(int j=n-1;j>=0;j--)if(!piv[j].empty()){int z=0;for(int k=j+1;k<n;k++)z=(z+piv[j][k]*v[k])%p;v[j]=md(-z);}
 cout<<"section\n";for(int j=0;j<n;j++)if(v[j])for(auto [c,l,m]:b[j])cout<<c<<" "<<l<<" "<<m<<" "<<v[j]<<"\n";}
}
int main(int argc, char **argv){if(argc>1)p=stoi(argv[1]); if(argc>2) order=stoi(argv[2]);if(order==4)compute(0,2);else{compute(1,4);compute(0,3);}}
