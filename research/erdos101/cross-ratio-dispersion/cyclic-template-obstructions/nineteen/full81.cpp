#include <cstdint>
#include <cstdio>
using B=__uint128_t;
const B all=(B(1)<<81)-1;
B rot(B x,int d){return ((x<<d)&all)|(x>>(81-d));}
long long tried,solutions;
void walk(int lo,int left,B a,B once,B twice){
 if(!left){++tried;if(twice==all){++solutions;printf("solution %llu %llu\n",(unsigned long long)(a>>64),(unsigned long long)a);}return;}
 for(int j=lo;j<=41-left;j++){
   B x=rot(a,j), y=rot(a,81-j);
   B two=twice|(once&x)|((once|x)&y)|((once|x|y)&1);
   walk(j+1,left-1,a|(B(1)<<j)|(B(1)<<(81-j)),once|x|y|1,two);
 }
}
int main(){walk(2,8,1|(B(1)<<1)|(B(1)<<80),1|(B(1)<<1)|(B(1)<<80),0);printf("%lld %lld\n",tried,solutions);}
