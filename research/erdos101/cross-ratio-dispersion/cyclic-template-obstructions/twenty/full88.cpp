#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
long long choose(int n,int k){
 long long v=1;
 for(int i=1;i<=k;++i)v=v*(n-i+1)/i;
 return v;
}
struct Search {
 int c,limit,hi;
 std::array<int,20> a{};
 std::array<int,88> counts{};
 long long rejected=0,solutions=0;
 int extra=0;
 void update(int t,int d){
  if(d==1)extra+=(counts[t]++>=2 && t!=c);
  else extra-=(--counts[t]>=2 && t!=c);
 }
 void run(int n,int start){
  int need=(20-n)/2;
  if(extra>limit){
   rejected+=choose(hi-start+1,need);
   return;
  }
  if(!need){
   assert(*std::min_element(counts.begin(),counts.end())>=2);
   ++solutions;return;
  }
  for(int i=start;i<=hi-need+1;++i){
   int x=c?(i+1)%88:i;
   int y=(88+c-x)%88;
   for(int h=0;h<n;++h){
    update((a[h]+x)%88,1);update((a[h]+y)%88,1);
   }
   update(c,1);a[n]=x;a[n+1]=y;
   run(n+2,i+1);
   for(int h=0;h<n;++h){
    update((a[h]+x)%88,-1);update((a[h]+y)%88,-1);
   }
   update(c,-1);
  }
 }
};
int main(){
 for(int mode:{0,1,2}){
  int c=mode==1;
  bool fixed=mode==2;
  Search s{c,fixed?7:6,43};
  if(fixed){s.a[1]=44;s.update(44,1);}
  s.run(fixed?2:0,c?0:1);
  assert(s.rejected+s.solutions==choose(c?44:43,fixed?9:10));
  std::cout<<mode<<" "<<s.rejected<<" "<<s.solutions<<std::endl;
 }
}
