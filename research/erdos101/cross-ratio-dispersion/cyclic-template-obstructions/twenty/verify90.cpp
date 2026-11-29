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
 std::array<int,90> counts{};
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
   int x=c?(i+1)%90:i;
   int y=(90+c-x)%90;
   for(int h=0;h<n;++h){
    update((a[h]+x)%90,1);update((a[h]+y)%90,1);
   }
   update(c,1);a[n]=x;a[n+1]=y;
   run(n+2,i+1);
   for(int h=0;h<n;++h){
    update((a[h]+x)%90,-1);update((a[h]+y)%90,-1);
   }
   update(c,-1);
  }
 }
};
int main(){
 for(int c:{0,1}){
  Search s{c,c?2:3,44};
  if(!c){s.a[1]=45;s.update(45,1);}
  // Odd c: i=0,...,44 supplies x=1,...,45 with partners 0,89,...,46.
  s.run(c?0:2,c?0:1);
  assert(s.rejected+s.solutions==choose(c?45:44,c?10:9));
  std::cout<<c<<" "<<s.rejected<<" "<<s.solutions<<std::endl;
 }
}
