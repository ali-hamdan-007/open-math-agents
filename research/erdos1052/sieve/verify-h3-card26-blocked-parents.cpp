#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using I = int64_t;
using Wide = __int128_t;
constexpr I ONE = I(1)<<44;
constexpr int LIMIT=100000, PRIME_LIMIT=146*LIMIT;
I up(I n,I d) { return (Wide(n)*ONE+d-1)/d; }
I mul(I a,I b) { return (Wide(a)*b+ONE-1)/ONE; }
I divup(I a,I b) { return (Wide(a)*ONE+b-1)/b; }
I per(I a,int b) { return (a+b-1)/b; }
I general=up(350,156), Z=up(257,256);
std::vector<char> prime(PRIME_LIMIT+1,1);
std::vector<int> candidates, fixed;
I floored_full[LIMIT+1], floored_default[LIMIT+1];
void init(){
 prime[0]=prime[1]=0;
 for(int k=2;k*k<=PRIME_LIMIT;++k) if(prime[k]) for(int l=k*k;l<=PRIME_LIMIT;l+=k) prime[l]=0;
 for(int p=7;p<10000;++p) if(prime[p]) candidates.push_back(p);
 for(int d=2;d<=LIMIT;d+=6){
  int p=d-1;
  I full=Wide(350)*ONE/(I(156)*d);
  floored_full[d]=full;
  if(p<13 || !prime[p]) {floored_default[d]=full; continue;}
  I w;
  if(p==19) w=up(1,19)+std::max(up(2,150),up(1,37)+std::max(up(2,294),up(1,73)+up(2,582)));
  else if(p==31) w=up(1,31)+std::max(up(2,246),up(1,61)+up(2,486));
  else {
   int k=2;
   for (;k<146;k+=6) if(prime[k*p-1]) break;
   w=up(1,p)+up(2,k*p-2);
  }
  floored_default[d]=std::max(I(0),full-w);
 }
}
struct Core {I m, j, abundance, discount; std::vector<int> smooth;
 std::array<I,5> supply{{ONE,ONE,ONE,ONE,ONE}};
};
Core add(const Core& prev,int p){
 Core curr=prev;
 if(p%5==2 || p%5==3){
  I square=I(p)*p; I factor=square+1; int cost=0;
  while(factor%5==0){++cost; factor/=5;}
  I denom_power=(p%3==2)?square*square:square*p;
  I correction=up(denom_power+1,denom_power+denom_power/square);
  for(int j=0;j<=4;++j){
   curr.supply[j]=mul(prev.supply[j],correction);
   if(j>=cost) curr.supply[j]=std::max(curr.supply[j],prev.supply[j-cost]);
  }
 }

 curr.m=mul(prev.m,up(p,p-1));
 curr.j=mul(prev.j,up(p,p-(p%3==1?1:-1)));
 curr.abundance=mul(prev.abundance,ONE+up(1,I(p)*p));
 for(int d:prev.smooth){
  if(d==p+1) curr.discount+=floored_full[d]-floored_default[d];
  I h=I(d)*p;
  while(h<=LIMIT){
   curr.smooth.push_back(h); curr.discount+=floored_default[h]; h*=p;
  }
 }
 return curr;
}
I bound(const Core& c,int index,int remain){
 if(index+remain>=int(candidates.size())) throw 1;
 I D=Z, core=c.abundance;
 for(int i=0;i<remain;i++){
  int p=candidates[index+i];
  D=mul(D,up(p,p-1)); core=mul(core,ONE+up(1,I(p)*p));
 }
 int d=2*(remain?std::min(257,candidates[index]):257);
 I maxpar=per(c.m+per(c.j,3),2);
 I tail_savings=0;
 auto has=[](int p){return std::binary_search(fixed.begin(),fixed.end(),p);};
 if(has(37) && !has(19)) tail_savings+=ONE/37+ONE/73+2*ONE/582-up(2,150);
 if(has(61) && !has(31)) tail_savings+=ONE/61+2*ONE/486-up(2,246);
 I w=mul(general,maxpar)-c.discount-tail_savings+mul(mul(up(d,d-1)+up(d,d-2),maxpar),D-ONE);
 if(w<0 || w>=ONE) return 3*ONE;
 I term=ONE,sum=ONE;
 for(int i=1;i<=4;++i) {term=per(mul(term,w),i); sum+=term;}
 term=per(mul(term,w),5);
 sum+=divup(term,ONE-per(w,6));
 return mul(core,sum);
}
uint64_t leaves=0; I worst=0; std::vector<int> worst_fixed; int worst_b=0,worst_remaining=0;
void report(I v) {for(int p:fixed) std::cout<<' '<<p; std::cout<<"; upper "<<static_cast<long long>((Wide(v)*1000000000000LL+ONE-1)/ONE)<<"/10^12\n";}
const int leaf_primes[4]={19,79,199,499};
const int costs[4]={1,1,2,3};
std::array<std::array<I,5>,16> make_loss(){
 std::array<std::array<I,5>,16> loss;
 for(int mask=0;mask<16;++mask){
  loss[mask].fill(ONE);
  for(int kept=0;kept<16;++kept){
   int cost=0; I missing=0;
   for(int i=0;i<4;++i){
    if(mask&(1<<i)) continue;
    if(kept&(1<<i)) cost+=costs[i]; else missing+=ONE/leaf_primes[i];
   }
   for(int j=cost;j<=4;++j) loss[mask][j]=std::min(loss[mask][j],missing);
  }
 }
 return loss;
}
I mixed_low(const Core& c){
 static const auto loss=make_loss();
 int mask=0;
 for(int i=0;i<4;++i) if(std::binary_search(fixed.begin(),fixed.end(),leaf_primes[i])) mask|=1<<i;
 I forced13=std::binary_search(fixed.begin(),fixed.end(),7) && !std::binary_search(fixed.begin(),fixed.end(),13)?ONE/51:0;
 I best=0;
 for(int budget:{2,4}){
  I fivefactor=budget==2?ONE:up(626*25,625*26);
  for(int leaves=0;leaves<=budget;++leaves){
   I numerator=mul(fivefactor,c.supply[budget-leaves]);
   I denominator=ONE+loss[mask][leaves]+(budget==2?forced13:0);
   best=std::max(best,divup(numerator,denominator));
  }
 }
 return best;
}
std::vector<int> nonseed_targets[10000];
void init_targets(){
 for(int p:candidates){
  int n=p*p+1;
  for(int d=2;d*d<=n;++d){
   if(n%d) continue;
   while(n%d==0) n/=d;
   if(d%3==2 && d!=2 && d!=5 && (d<257 || d%96!=65)) nonseed_targets[p].push_back(d);
  }
  if(n>2 && n!=5 && n%3==2 && (n<257 || n%96!=65)) nonseed_targets[p].push_back(n);
 }
}
I frac_other(int p){I sq=I(p)*p, v=p%3==2?sq*sq:sq*p;return up(v+1,v+v/sq);}
I high_multiplier(int b,int remain){
 auto has=[](int p){return std::binary_search(fixed.begin(),fixed.end(),p);};
 I result=up(15626*25,15625*26);
 bool triple_paid=false;
 I no13_supply=ONE;
 for(int p:fixed){
  bool forced=false;
  for(int q:nonseed_targets[p]) if((remain==0 || q<b) && !has(q)){forced=true;break;}
  if(forced){
   result=mul(result,frac_other(p));
   if(p==17 || p==29 || p==41) triple_paid=true;
  } else if((p*p+1)%13==0) no13_supply=mul(no13_supply,frac_other(p));
 }
 if(!triple_paid && has(17) && has(29) && has(41)) result=mul(result,std::max({frac_other(17),frac_other(29),frac_other(41)}));
 if(has(7) && !has(13)){
  // The 13 alternative and the 7 alternative can lose the same leaf.
  // Use the better of their two independent whole estimates.
  I block=std::max(no13_supply,divup(ONE,ONE+ONE/51));
  if(!has(97)) block=std::min(block,std::max(frac_other(7),divup(ONE,ONE+ONE/97)));
  result=mul(result,block);
 }
 return result;
}
bool certify(const Core& c,int index,int remain){
 I low=mixed_low(c);
 for(;;++index){
  I total=bound(c,index,remain);
  if(total>=2*ONE && total<3*ONE) total=mul(total,std::max(low,high_multiplier(candidates[index],remain)));
  if(total<2*ONE){
   ++leaves;
   if(total>worst) {worst=total; worst_fixed=fixed; worst_b=candidates[index]; worst_remaining=remain;}
   return true;
  }
  if(!remain){ std::cout<<"barrier"; report(total); return false; }
  int p=candidates[index]; fixed.push_back(p);
  if(!certify(add(c,p),index+1,remain-1)) return false;
  fixed.pop_back();
 }
}
int main(int argc,char**argv){
 init(); init_targets();
 Core c{ONE,ONE,mul(ONE+up(1,1<<16),ONE+up(1,257*257)),0,{}};
 for(int d=1;d<=LIMIT;d*=2){c.smooth.push_back(d); c.discount+=floored_default[d];}
 c=add(c,5);
 int card=argc>1?std::stoi(argv[1]):14;
 bool result=certify(c,0,card-2);
 fixed=worst_fixed;
 std::cout<<"card="<<card<<" closed="<<result<<" leaves="<<leaves<<" tail_start="<<worst_b<<" remaining="<<worst_remaining<<" max_closed"; report(worst);
 return result?0:1;
}

