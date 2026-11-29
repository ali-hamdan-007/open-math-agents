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

struct Target {
 int p;
 std::vector<int> roots;
};
const std::array<Target,5> targets{{
 {7,{13,97,139,223,349}},
 {11,{43,109,241,439,967}},
 {17,{67,271,577,1087,1699}},
 {19,{37,151,379,607,2887}},
 {23,{229,367,919,1471,4231}}
}};
using Masks=std::array<uint8_t,targets.size()>;
struct BranchMultipliers {
 I square;
 I elevated;
};
using Table=std::array<std::array<BranchMultipliers,32>,targets.size()>;
using BudgetTable=std::array<I,5>;
// For each target, mask of repeated (ineligible) leaves, and local 5 budget.
using RowProfiles = std::array<std::array<BudgetTable,32>,targets.size()>;
RowProfiles cross_profile;
constexpr int tracked[] = {139,349,109,439,1699,379,229,919};

int valuation(int n,int p) {
 int v=0;
 while(n%p==0) {n/=p;++v;}
 return v;
}

Table penalty;
int square_cost(int p){
 int cost=0;
 for(int x=p*p+1;x%5==0;x/=5)++cost;
 return cost;
}
I root_correction(int p,int e){
 if(e==2) return ONE;
 // 1+p^{-e} <= 1+p^{-min(e,4)}.
 I power=I(p)*p*p; if(e>=4)power*=p;
 return up(power+1,power+power/(I(p)*p));
}
void init_penalties(){
 for(size_t j=0;j<targets.size();++j){
  const auto &t=targets[j];
  for(int mask=0;mask<32;++mask){
   // Costed source leaves for e_p=2,3. At e_p>=4 use the core saving alone.
   BranchMultipliers bounds{ONE,root_correction(t.p,4)};
   for(int e:{2,3}) {
    if(t.p%3==2 && e==3)continue;
    I min_loss=ONE;
    for(int kept=0;kept<32;++kept){
     int cost=0; I missing=0;
     for(unsigned k=0;k<t.roots.size();k++) {
      if(mask&(1<<k))continue;
      const int q=t.roots[k];
      if(kept&(1<<k)){
       for(int x=q+1;x%t.p==0;x/=t.p)++cost;
      }else missing+=ONE/q;
     }
     if(cost<=e)min_loss=std::min(min_loss,missing);
    }
    const I branch=divup(root_correction(t.p,e),ONE+min_loss);
    if(e==2)bounds.square=branch;
    else bounds.elevated=std::max(bounds.elevated,branch);
   }
   auto& profile=cross_profile[j][mask];
   for(int kept=0;kept<32;++kept){
    // Erased leaves have no possible charge or omitted baseline weight.
    if(kept&mask)continue;
    int own=0, five=0;
    I omitted=0;
    for(unsigned k=0;k<t.roots.size();++k){
     if(mask&(1<<k))continue;
     int q=t.roots[k];
     if(kept&(1<<k)){
      own+=valuation(q+1,t.p);
      if(std::find(std::begin(tracked),std::end(tracked),q)!=std::end(tracked))
       five+=valuation(q+1,5);
     }else omitted+=ONE/q;
    }
    // At exponent at least four drop the target's own cap, retaining the
    // shared five cost of kept leaves. Exponent three is allowed at p=1 mod 3.
    I elevated=root_correction(t.p,4);
    if(t.p%3==1 && own<=3)elevated=std::max(elevated,root_correction(t.p,3));
    elevated=divup(elevated,ONE+omitted);
    for(int j5=five;j5<=4;++j5)profile[j5]=std::max(profile[j5],elevated);
    if(own<=2){
     const I square=divup(ONE,ONE+omitted);
     for(int j5=five+square_cost(t.p);j5<=4;++j5)
      profile[j5]=std::max(profile[j5],square);
    }
   }
   penalty[j][mask]=bounds;
  }
 }
}
struct Core {I m, j, abundance, discount;
 Masks masks{}; unsigned active=0; I many=ONE;
 BudgetTable supply{{ONE,ONE,ONE,ONE,ONE}};
 // For each total budget (2 or 4) and residual capacity for the other
 // repeated components, precompute the best multiplier from targets/5-leaves.
 std::array<BudgetTable,2> allowances{};
 unsigned five_mask=0;
 bool repeated13=false;
};
// A smooth denominator has one representation at each increasing-prime stage.
// Bins let an added prime p visit only old denominators at most LIMIT/p.
constexpr int bin_count=17;
std::array<std::vector<int>,bin_count> smooth_bins;
std::array<uint8_t,LIMIT+1> present{};
using Checkpoint=std::array<unsigned,bin_count>;
int smooth_bin(int d) {return 31-__builtin_clz(static_cast<unsigned>(d));}
void mark(int d) {smooth_bins[smooth_bin(d)].push_back(d);present[d]=true;}
Checkpoint save(){
 Checkpoint cp;
 for(int i=0;i<bin_count;++i)cp[i]=smooth_bins[i].size();
 return cp;
}
void restore(const Checkpoint& cp){
 for(int i=0;i<bin_count;++i){
  auto& row=smooth_bins[i];
  while(row.size()>cp[i]){present[row.back()]=false;row.pop_back();}
 }
}
void refresh(Core& curr);
Core add(const Core& prev,int p){
 Core curr=prev;
 bool modified=false;
 bool is_target=false;
 for(size_t i=0;i<targets.size();++i){
  const auto &t=targets[i];
  if(p==t.p){ curr.active|=(1<<i); modified=true; is_target=true; }
  if((prev.active&(1<<i))==0)continue;
  auto pos=std::lower_bound(t.roots.begin(),t.roots.end(),p);
  if(pos<t.roots.end() && *pos==p){
   curr.masks[i]|=1<<(pos-t.roots.begin()); modified=true;
  }
 }
 const std::array<int,4> five_leaves={{19,79,199,499}};
 for(unsigned i=0;i<five_leaves.size();++i){
  if(p==five_leaves[i]){curr.five_mask|=1U<<i;modified=true;}
 }
 if(p==13){curr.repeated13=true;modified=true;}
 if(p==5)modified=true;
 if(modified){
  curr.many=ONE;
  for(size_t i=0;i<targets.size();++i) if(curr.active&(1<<i)){
   const auto bounds=penalty[i][curr.masks[i]];
   curr.many=mul(curr.many,std::max(bounds.square,bounds.elevated));
  }
 }
 if(modified)refresh(curr);
 if(!is_target && (p%5==2 || p%5==3)){
  const I square=I(p)*p;
  const int cost=square_cost(p);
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
 if(present[p+1])curr.discount+=floored_full[p+1]-floored_default[p+1];
 const int largest=LIMIT/p;
 for(int i=smooth_bin(largest);i>=0;--i){
  for(int d:smooth_bins[i]){
   if(d>largest)continue;
   for(I h=I(d)*p;h<=LIMIT;h*=p){mark(h);curr.discount+=floored_default[h];}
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
 I w=mul(general,maxpar)-c.discount+mul(mul(up(d,d-1)+up(d,d-2),maxpar),D-ONE);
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
void refresh(Core& curr){
 static const auto losses=make_loss();
 BudgetTable targets_only;
 targets_only.fill(ONE);
 for(std::size_t i=0;i<targets.size();++i){
  if(!(curr.active&(1U<<i)))continue;
  const auto& profile=cross_profile[i][curr.masks[i]];
  BudgetTable next{};
  for(int b=0;b<=4;++b)
   for(int share=0;share<=b;++share)
    next[b]=std::max(next[b],mul(targets_only[b-share],profile[share]));
  targets_only=next;
 }
 const I forced13=(curr.active&1U) && !curr.repeated13 ? ONE/51 : 0;
 for(int budget:{2,4}){
  const I fivefactor=budget==2?ONE:up(626*25,625*26);
  const I tail=budget==2?forced13:0;
  auto& allowance=curr.allowances[budget/2-1];
  for(int left=0;left<=budget;++left){
   I best=0;
   for(int t=0;t<=budget-left;++t){
    const I numerator=mul(fivefactor,targets_only[budget-left-t]);
    const I denominator=ONE+losses[curr.five_mask][t]+tail;
    best=std::max(best,divup(numerator,denominator));
   }
   allowance[left]=best;
  }
 }
}
std::array<I,3> multipliers(const Core& c){
 std::array<I,3> out{{0,0,mul(up(15626*25,15625*26),c.many)}};
 for(int b:{2,4}){
  const auto& allowance=c.allowances[b/2-1];
  for(int j=0;j<=b;++j)
   out[b/2-1]=std::max(out[b/2-1],mul(c.supply[j],allowance[j]));
 }
 return out;
}
I combined_multiplier(const Core& c){
 const auto m=multipliers(c);
 return *std::max_element(m.begin(),m.end());
}
bool certify(const Core& c,int index,int remain){
 I multiplier=combined_multiplier(c);
 for(;;++index){
  I total=bound(c,index,remain);
  if(total<3*ONE) total=mul(total,multiplier);
  if(total<2*ONE){
   ++leaves;
   if(total>worst) {worst=total; worst_fixed=fixed; worst_b=candidates[index]; worst_remaining=remain;}
   return true;
  }
  if(!remain){ std::cout<<"barrier"; report(total); return false; }
  int p=candidates[index]; fixed.push_back(p);
  auto cp=save();
  if(!certify(add(c,p),index+1,remain-1)) return false;
  restore(cp);fixed.pop_back();
 }
}
int main(int argc,char**argv){
 init(); init_penalties();
 Core c{ONE,ONE,mul(ONE+up(1,1<<16),ONE+up(1,257*257)),0};
 for(int d=1;d<=LIMIT;d*=2){mark(d); c.discount+=floored_default[d];}
 c=add(c,5);
 if(argc>2){
  const int start=std::stoi(argv[1]);
  const int remaining=std::stoi(argv[2]);
  for(int i=3;i<argc;++i){
   const int p=std::stoi(argv[i]);
   if(p<7 || p>=10000 || !prime[p] || (!fixed.empty() && fixed.back()>=p)) return 2;
   fixed.push_back(p);
   c=add(c,p);
  }
  const auto begin=std::lower_bound(candidates.begin(),candidates.end(),start);
  if(begin==candidates.end() || *begin!=start || remaining<0 ||
     (remaining>0 && !fixed.empty() && fixed.back()>=start)) return 2;
  const I ordinary=bound(c,begin-candidates.begin(),remaining);
  I total=ordinary;
  if(ordinary<3*ONE) total=mul(ordinary,combined_multiplier(c));
  const auto m=multipliers(c);
  if(ordinary<3*ONE){
   std::cout<<"case ceilings /10^12";
   for(I k:m)std::cout<<' '<<static_cast<long long>((Wide(mul(ordinary,k))*1000000000000LL+ONE-1)/ONE);
   std::cout<<'\n';
  }
  std::cout<<"probe";
  report(total);
  return total<2*ONE?0:1;
 }
 int card=argc>1?std::stoi(argv[1]):14;
 bool result=certify(c,0,card-2);
 fixed=worst_fixed;
 std::cout<<"card="<<card<<" closed="<<result<<" leaves="<<leaves<<" tail_start="<<worst_b<<" remaining="<<worst_remaining<<" max_closed"; report(worst);
 return result?0:1;
}
