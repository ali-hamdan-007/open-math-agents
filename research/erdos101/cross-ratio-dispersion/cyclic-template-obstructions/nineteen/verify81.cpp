#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>

int fold(int a) {
    a=(a+81)%81;
    return std::min(a,81-a);
}
long long choose(int n,int k) {
    long long v=1;
    for(int i=1;i<=k;++i) v=v*(n-i+1)/i;
    return v;
}
struct Search {
    std::array<int,9> a{};
    std::array<int,41> count{};
    long long rejected=0, solutions=0;
    void run(int n,int start,int surplus) {
        if(surplus>1) {
            rejected+=choose(41-start,9-n);
            return;
        }
        if(n==9) {
            assert(surplus==1 && *std::min_element(count.begin()+1,count.end())>=2);
            ++solutions;
            return;
        }
        for(int x=start;x<=40-(8-n);++x) {
            int updates[17], size=0;
            updates[size++]=x;
            for(int i=0;i<n;++i) {
                updates[size++]=fold(x+a[i]);
                updates[size++]=fold(x-a[i]);
            }
            int new_surplus=surplus;
            for(int i=0;i<size;++i) new_surplus+=(count[updates[i]]++>=2);
            a[n]=x;
            run(n+1,x+1,new_surplus);
            for(int i=0;i<size;++i) --count[updates[i]];
        }
    }
};
int main() {
    Search s;
    s.a[0]=1;
    s.count[1]=1;
    s.run(1,2,0);
    assert(s.solutions+s.rejected==choose(39,8));
    std::cout<<s.rejected<<" "<<s.solutions<<"\n";
}
