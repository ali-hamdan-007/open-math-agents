from itertools import combinations
from collections import defaultdict
n,r=4900,49
H=set(range(0,n,r))
D=set(range(2*r))-H
B=H|D
used=defaultdict(list)
for d in D:
    for h in H:
        x=(-d-h)%n
        if x not in B:
            used[x].extend([d,h])
w={x:sum(1<<i for i in anchors) for x,anchors in used.items()}
assert all(len(a)==len(set(a))==4 for a in used.values())
assert all((x+u+v)%n==0 for x,a in used.items() for u,v in (a[:2],a[2:]))
c=0
for x,y in combinations(sorted(w),2):
    z=(-x-y)%n
    if z>y and z in w and (w[x]|w[y]|w[z]).bit_count()==12:
        c+=1
print(n,len(B),len(w),c,6*c/n**2)
