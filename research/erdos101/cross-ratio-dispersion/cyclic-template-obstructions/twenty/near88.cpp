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
    std::array<int,20> anchors{};
    std::array<int,88> counts{};
    long long rejected=0,solutions=0;
    int surplus=0, singleton=1;
    void update(int t,int sign) {
        if(sign>0) surplus+=(counts[t]++>=2 && t!=0);
        else surplus-=(--counts[t]>=2 && t!=0);
    }
    void run(int n,int start,int even,int odd) {
        if(surplus>7) {
            int num_even=21-(start-1)/2;
            int num_odd=44-start-num_even-(singleton>=start);
            rejected+=choose(num_even,even)*choose(num_odd,odd);
            return;
        }
        if(even+odd==0) {
            assert(*std::min_element(counts.begin(),counts.end())>=2);
            ++solutions;
            return;
        }
        for(int x=start;x<=43;++x) {
            if(x==singleton) continue;
            if((x%2? odd : even)==0) continue;
            int y=88-x;
            for(int i=0;i<n;++i) {
                update((anchors[i]+x)%88,1);
                update((anchors[i]+y)%88,1);
            }
            update(0,1);
            anchors[n]=x;anchors[n+1]=y;
            run(n+2,x+1,even-(x%2==0),odd-(x%2==1));
            update(0,-1);
            for(int i=0;i<n;++i) {
                update((anchors[i]+x)%88,-1);
                update((anchors[i]+y)%88,-1);
            }
        }
    }
};
int main() {
    for(int singleton:{1,11}){
        Search s;
        s.singleton=singleton;
        s.anchors[0]=0;s.anchors[1]=singleton;
        s.update(singleton,1);
        s.run(2,1,3,6);
        s.run(2,1,6,3);
        assert(s.rejected+s.solutions==2*choose(21,3)*choose(21,6));
        std::cout<<singleton<<" "<<s.rejected<<" "<<s.solutions<<std::endl;
    }
}
