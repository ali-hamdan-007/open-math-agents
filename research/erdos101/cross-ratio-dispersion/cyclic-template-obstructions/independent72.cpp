#include <iostream>
using W=unsigned __int128;
constexpr W mask=(W(1)<<72)-1;
struct S {
 W a=0,once=0,twice=0;
 void add(int x){ W t=((a<<x)|(a>>(72-x)))&mask; twice|=once&t; once|=t; a|=W(1)<<x; }
};
long long n=0,hits=0;
void visit(S s,int lo,int need,int center){
 if(!need){++n;hits+=s.twice==mask;return;}
 // center 1 orbits {i,1-i} for i=1..36; center 0 orbits {i,-i}, i=1..35
 for(int i=lo;i<=36+center-need;++i){
  S b=s; b.add(i); b.add((72+center-i)%72);visit(b,i+1,need-1,center);
 }
}
int main(){
 for(int f:{0,2,1}){
  n=hits=0;S s;if(f==2){s.add(0);s.add(36);}
  visit(s,1,f==2?8:9,f==1);std::cout<<f<<" "<<n<<" "<<hits<<std::endl;
 }
}
