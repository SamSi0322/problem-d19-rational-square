#include <algorithm>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <utility>
#include <vector>
using namespace std;

// F_p[i] elements have integer encoding (real part) + p*(imaginary part).
struct Field {
    int p;
    vector<int> inv_base, inv, root;
    explicit Field(int prime):p(prime),inv_base(p),inv(p*p),root(p*p,-1) {
        inv_base[1]=1;
        for (int a=2;a<p;++a) inv_base[a]=p-(p/a)*inv_base[p%a]%p;
        for (int a=0;a<p*p;++a) {
            root[mul(a,a)]=a;
            if (a) inv[a]=mul(conj(a),inv_base[norm(a)]);
        }
    }
    int pack(int a,int b)const{return (a%p+p)%p + p*((b%p+p)%p);}
    int add(int a,int b)const{return pack(a%p+b%p,a/p+b/p);}
    int sub(int a,int b)const{return pack(a%p-b%p,a/p-b/p);}
    int mul(int a,int b)const{return pack((a%p)*(b%p)-(a/p)*(b/p),(a%p)*(b/p)+(a/p)*(b%p));}
    int conj(int a)const{return pack(a%p,-(a/p));}
    int norm(int a)const{return ((a%p)*(a%p)+(a/p)*(a/p))%p;}
    int cube_minus_x(int a)const{return sub(mul(mul(a,a),a),a);}
};
using Point=pair<int,int>;
const Point O={-1,-1};
Point add(const Field& f, Point a, Point b){
    if(a==O) return b;
    if(b==O) return a;
    auto [x,y]=a; auto [u,v]=b;
    if(x==u && f.add(y,v)==0)return O;
    int num=x==u?f.sub(f.mul(3%f.p,f.mul(x,x)),1):f.sub(v,y);
    int den=x==u?f.add(y,y):f.sub(u,x);
    int slope=f.mul(num,f.inv[den]);
    int z=f.sub(f.sub(f.mul(slope,slope),x),u);
    return {z,f.sub(f.mul(slope,f.sub(x,z)),y)};
}
Point cm(const Field&f,Point a){return a==O?O:Point{f.sub(0,a.first), f.mul(f.p,a.second)};}
bool prime(int p){for(int q=2;q*q<=p;++q)if(p%q==0)return false;return p>=2;}
int main(){
    for(int p=3;p<=324;p+=4){
        if(!prime(p)) continue;
        Field f(p);
        vector<Point> group={O},real={O};
        for(int x=0;x<p*p;++x){
            int y=f.root[f.cube_minus_x(x)];
            if(y<0)continue;
            group.emplace_back(x,y);
            if(x<p&&y<p)real.emplace_back(x,y);
            if(y){
                int v=f.sub(0,y);
                group.emplace_back(x,v);
                if(x<p&&v<p)real.emplace_back(x,v);
            }
        }
        assert(group.size()==size_t((p+1)*(p+1))&&real.size()==size_t(p+1));
        set<Point> twice,subgroup;
        for(auto a:real)twice.insert(add(f,a,a));
        for(auto a:twice)for(auto b:twice)subgroup.insert(add(f,a,cm(f,b)));
        vector<bool> squares(p);for(int a=0;a<p;++a)squares[a*a%p]=true;
        map<Point,int> seen;
        vector<int> witnesses, boundary, nonsquare, lifts;
        for(auto seed:group){
            if(seen.count(seed))continue;
            int w=0,cut=0,bad=0,lift=0;
            for(auto h:subgroup){
                Point pt=add(f,seed,h);
                assert(seen.emplace(pt,witnesses.size()).second);
                if(pt==O){++cut;lift+=squares[2];continue;}
                int x=pt.first;
                if(x==0||x==1||x==p-1||x==p||x==f.sub(0,p)){
                    ++cut;
                    if(x==1||x==p-1||x==p||squares[2])++lift;
                    continue;
                }
                int norm=f.norm(f.sub(x,p))*f.inv_base[2]%p;
                if(squares[norm])++w;else ++bad;
            }
            witnesses.push_back(w);boundary.push_back(cut);nonsquare.push_back(bad);lifts.push_back(w+lift);
        }
        assert(seen.size()==group.size());
        const int poor=count(witnesses.begin(),witnesses.end(),0);
        int strict_bad=0;
        for(size_t j=0;j<witnesses.size();++j) strict_bad+=(witnesses[j]==0 && boundary[j]==0);
        cout<<"p="<<p<<" cosets="<<witnesses.size()<<" min="<<*min_element(witnesses.begin(),witnesses.end())
            <<" no_affine_witness="<<poor<<" no_witness_or_boundary="<<strict_bad
            <<" locally_empty="<<count(lifts.begin(),lifts.end(),0)<<"\n";
        assert(count(lifts.begin(),lifts.end(),0)==(p==3 ? 8 : p==7||p==11 ? 2 : 0));
        if(p>11)continue;
        for(int s:{1,-1}){
            // E_s=E_1. For s=-1 change point by conjugation before testing.
            // N(-x-i)=N(conj(x)-i). Class ids always refer to E_1.
            set<Point> seeds;
            if(squares[2])seeds={O,{0,0}};
            for(int k=1;k<p;++k){
                const int k2=k*k%p;
                for(int rho=0;rho<p;++rho){
                    if((2*k2*rho*rho-k2*k2-1)%p)continue;
                    seeds.emplace(k2*p,f.pack(-rho*k2,rho*k2));
                }
            }
            auto kummer=[&](Point P){
                if(P==O)return 0;
                int x=P.first;
                int a=x?x:(p-1), b=(x-s+p)%p;
                if(b==0)b=2%p;
                return 2*int(!squares[a])+int(!squares[b]);
            };
            vector<Point> rep(4);
            vector<bool> has(4);
            for(Point P:real){int j=kummer(P);rep[j]=P;has[j]=true;}
            assert(count(has.begin(),has.end(),true)==4);
            cout<<"  kernel="<<s<<" seed_reductions="<<seeds.size();
            vector<int> union_masks(4), intersection_masks(4,15);
            for(Point seed:seeds){
                vector<int> masks(4);
                for(int a=0;a<4;++a)for(int b=0;b<4;++b){
                    Point W=add(f,seed,add(f,rep[a],cm(f,rep[b])));
                    if(s==-1 && W!=O)W={f.conj(W.first),f.conj(W.second)};
                    if(lifts.at(seen.at(W)))masks[a]|=1<<b;
                }
                for(int j=0;j<4;++j){union_masks[j]|=masks[j];intersection_masks[j]&=masks[j];}

            }
            const vector<int> expected=s==1 ? vector<int>{9,6,6,9} :
                (p==7 ? vector<int>{5,10,5,10} : vector<int>{10,5,10,5});
            assert(union_masks==expected && intersection_masks==expected);
            cout<<" allowed_rows=";
            for(int a:union_masks)cout<<a<<",";
            cout<<" common_rows=";
            for(int a:intersection_masks)cout<<a<<",";
            cout<<"\n";
        }
    }
}
