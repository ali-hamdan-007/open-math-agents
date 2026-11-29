#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>

int fold(int a) {
    a=(a+89)%89;
    return std::min(a,89-a);
}
long long choose(int n,int k) {
    long long v=1;
    for(int i=1;i<=k;++i) v=v*(n-i+1)/i;
    return v;
}
struct Search {
    std::array<int,10> a{};
    std::array<int,45> count{};
    long long rejected=0, solutions=0;
    void run(int n,int start,int surplus) {
        if(surplus>2) {
            rejected+=choose(45-start,10-n);
            return;
        }
        if(n==10) {
            assert(surplus==2 && *std::min_element(count.begin()+1,count.end())>=2);
            ++solutions;
            return;
        }
        for(int x=start;x<=44-(9-n);++x) {
            int updates[18], size=0;
            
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
    
    s.run(1,2,0);
    assert(s.solutions+s.rejected==choose(43,9));
    std::cout<<s.rejected<<" "<<s.solutions<<"\n";
}
