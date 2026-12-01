// g++ -O3 -std=c++17 escape_fast.cpp -o escape_fast && ./escape_fast 12000000
#include <vector>
#include <iostream>
#include <cmath>
#include <cstdlib>
using namespace std;
int main(int argc,char** argv){
  const int limit=argc==2?atoi(argv[1]):12000000;
  vector<short> r(limit+1);
  vector<int> spf(limit+1);
  for(int p=2;p<=limit;++p) if(!spf[p])
    for(int j=p;j<=limit;j+=p) if(!spf[j]) spf[j]=p;
  for(int y=1;1LL*y*y<=limit;y+=2)
    for(int x=0;1LL*y*y+2LL*x*x<=limit;++x) r[y*y+2*x*x]+=x?4:2;
  bool found128=false;
  for(int n=17;n<=limit;n+=16){
    if(n%80!=1 && n%80!=49) continue;
    int m=n; vector<int> ps;
    while(m>1){
      int p=spf[m]; m/=p;
      if(m%p==0||(p%8!=1&&p%8!=7)) break;
      ps.push_back(p);
    }
    // A rejected last prime cannot leave m==1 unless it has a disallowed residue.
    long long product=1;for(auto p:ps)product*=p;if(product!=n)continue;
    int val=r[n];
    for(int z=1;8LL*z*z<=n;++z) val+=2*(z%2?-1:1)*r[n-8*z*z];
    if(val && val%128==0 && (!found128||val%256==0)){
      cout<<n<<" T="<<val<<" factors";for(auto p:ps)cout<<" "<<p;cout<<endl;
      found128=true;if(val%256==0)return 0;
    }
  }
}
