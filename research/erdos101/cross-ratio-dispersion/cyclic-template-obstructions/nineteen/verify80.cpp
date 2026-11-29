#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
long long choose(int n,int k) {
    if(k<0 || n<k) return 0;
    long long v=1;
    for(int i=1;i<=k;++i) v=v*(n-i+1)/i;
    return v;
}
struct Search {
    std::array<int,19> anchors{};
    std::array<int,80> counts{};
    long long rejected=0,solutions=0;
    int surplus=0;
    void update(int t,int sign) {
        if(sign>0) surplus+=(counts[t]++>=2 && t!=0);
        else surplus-=(--counts[t]>=2 && t!=0);
    }
    void run(int n,int start,int even,int odd) {
        if(surplus>4) {
            int num_even=19-(start-1)/2;
            int num_odd=40-start-num_even;
            rejected+=choose(num_even,even)*choose(num_odd,odd);
            return;
        }
        if(even+odd==0) {
            assert(*std::min_element(counts.begin(),counts.end())>=2);
            ++solutions;
            return;
        }
        for(int x=start;x<=39;++x) {
            if((x%2? odd : even)==0) continue;
            int y=80-x;
            for(int i=0;i<n;++i) {
                update((anchors[i]+x)%80,1);
                update((anchors[i]+y)%80,1);
            }
            update(0,1);
            anchors[n]=x;anchors[n+1]=y;
            run(n+2,x+1,even-(x%2==0),odd-(x%2==1));
            update(0,-1);
            for(int i=0;i<n;++i) {
                update((anchors[i]+x)%80,-1);
                update((anchors[i]+y)%80,-1);
            }
        }
    }
};
int main() {
    Search s;
    s.anchors[0]=0;s.anchors[1]=1;s.anchors[2]=79;
    for(int t:{0,1,79}) s.update(t,1);
    s.run(3,2,3,5);
    assert(s.rejected+s.solutions==choose(19,3)*choose(19,5));
    std::cout<<s.rejected<<" "<<s.solutions<<"\n";
}
