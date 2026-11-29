from itertools import combinations,product
def partitions(n, mx):
    if n==0: yield ()
    for i in range(1,min(n,mx)+1):
        for x in partitions(n-i,i):yield (i,)+x
for es in partitions(11,7):
    found=set()
    for bs in product(range(2),repeat=len(es)):
        if any(4+2*e+b>18 for e,b in zip(es,bs)):continue
        H=sum(e*(e+b) for e,b in zip(es,bs)); D=4*H-204
        if D<0:continue
        lower=0
        for i,j in combinations(range(len(es)),2):
            d=max(5,2*(es[i]+es[j])+bs[i]+bs[j]-10)
            lower=max(lower,2*(d-4)*(d-5))
        if lower<=D:found.add(tuple(sorted(zip(es,bs),reverse=True)))
    if found:print(es,sorted(found))
