#include <cstdio>
using B=__uint128_t;
const B all=(B(1)<<80)-1;
B rot(B x,int d){return ((x<<d)&all)|(x>>(80-d));}
long long tried,solutions;
void walk(int lo,int even,int odd,B a,B once,B twice){
 if(!even&&!odd){++tried;solutions+=(twice==all);return;}
 for(int j=lo;j<=39;j++){
   if(j%2 ? !odd : !even)continue;
   B x=rot(a,j), y=rot(a,80-j);
   B two=twice|(once&x)|((once|x)&y)|((once|x|y)&1);
   walk(j+1,even-(j%2==0),odd-(j%2),a|(B(1)<<j)|(B(1)<<(80-j)),once|x|y|1,two);
 }
}
int main(){B a=1|(B(1)<<1)|(B(1)<<79);walk(2,3,5,a,a,0);printf("%lld %lld\n",tried,solutions);}
