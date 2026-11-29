#include <bit>
#include <cstdint>
#include <iostream>
using W=std::uint64_t;
struct State {
 W anchors=0, seen=0, twice=0;
 void add(unsigned x) {
   W sums=std::rotl(anchors,int(x));
   twice |= seen & sums;
   seen |= sums;
   anchors |= W(1)<<x;
 }
};
long long tested=0,hits=0;
void go(State v,int start,int need){
 if(!need){++tested;if(v.twice==~W(0))++hits;return;}
 for(int x=start;x<=32-need;++x){
   State branch=v; branch.add(x); branch.add(64-x);
   go(branch,x+1,need-1);
 }
}
int main(){
 State s;s.add(0);go(s,1,8);
 std::cout<<tested<<" "<<hits<<"\n";
 tested=hits=0;s.add(32);s.add(1);go(s,2,7);
 std::cout<<tested<<" "<<hits<<"\n";
}
