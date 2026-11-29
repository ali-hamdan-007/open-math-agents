#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
using namespace std;
using Vec=array<int,11>;
int T[11][11],I[11][11],inv89[89];
Vec rhs,spectrum, a;
int k,high,low,delta,stage[4];
int power(int b,int e){int v=1;while(e-- >0)v=v*b%89;return v;}
Vec transform(const Vec& v,int M[11][11]){
 Vec ans{};
 for(int j=0;j<11;++j){for(int i=0;i<11;++i)ans[j]+=v[i]*M[j][i];ans[j]%=89;}
 return ans;
}
void test(){
 ++stage[0];
 auto f=transform(a,T);
 for(int j=0;j<11;++j){if(!f[j])return;f[j]=spectrum[j]*inv89[f[j]]%89;}
 auto b=transform(f,I);
 int total=0;
 for(int z:b){if(z>4)return;total+=z;}
 if(total!=20-k)return;
 ++stage[1];
 Vec even{};
 for(int t=0;t<11;++t){
  int cross=0;
  for(int j=0;j<11;++j){
   int h=(t+11-j)%11;
   cross+=a[j]*b[h];
   even[t]+=a[j]*a[h]+b[j]*b[h];
   if(h==j)even[t]-=a[j]+b[j];
  }
  assert(cross==rhs[t]);
  even[t]=even[t]/2-8;
 }
 if(*min_element(even.begin(),even.end())<0)return;
 ++stage[2];
 printf("%d %d %d %d ",k,high,low,delta);
 for(auto v:{a,b,even}){for(int x:v)printf("%x",x);printf(" ");}
 puts("");
}
void fillrow(int i,int remain){
 if(i==11){if(!remain)test();return;}
 for(int j=max(0,remain-4*(10-i));j<=min(4,remain);++j){a[i]=j;fillrow(i+1,remain-j);}
}
int main(){
 for(int z=1;z<89;++z)inv89[z]=power(z,87);
 for(int i=0;i<11;++i)for(int j=0;j<11;++j){
  T[i][j]=power(2,(i*j)%11);
  I[i][j]=inv89[11]*power(2,(11-(i*j)%11)%11)%89;
 }
 for(auto s:{array{9,7,4},array{10,7,5},array{10,6,6}}){
  k=s[0];high=s[1];low=s[2];
  for(delta=0;delta<2;++delta){
   rhs.fill(8);rhs[0]+=high;rhs[delta]+=low;spectrum=transform(rhs,T);
   assert(*min_element(spectrum.begin(),spectrum.end())>0);
   fill(begin(stage),end(stage),0);
   fillrow(0,k);
   fprintf(stderr,"%d %d %d %d : %d %d %d\n",k,high,low,delta,stage[0],stage[1],stage[2]);
  }
 }
}
