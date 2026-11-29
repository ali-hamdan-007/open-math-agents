from collections import Counter
from itertools import product

def four(total):
    return [(a,b,c,total-a-b-c) for a in range(total+1)
            for b in range(total-a+1) for c in range(total-a-b+1)]

def sorted_shapes(hi,lo):
    return {(0,0,0,hi+lo),tuple(sorted((0,0,hi,lo)))}

for k in (9,10):
    shape_list = ((7,4),) if k==9 else ((7,5),(6,6))
    tallies = {p:Counter() for p in shape_list}
    for a,b in product(four(k), four(20-k)):
        # a_i counts residue 2i and b_i counts residue 2i+1 modulo 8.
        odd=tuple(sorted(sum(a[i]*b[(t-i)%4] for i in range(4))-22 for t in range(4)))
        matching=[p for p in shape_list if odd in sorted_shapes(*p)]
        if not matching: continue
        even=[0]*4
        for v,offset in ((a,0),(b,1)):
            for i in range(4):
                even[(2*i+offset)%4]+=v[i]*(v[i]-1)//2
                for j in range(i):
                    even[(i+j+offset)%4]+=v[i]*v[j]
        for p in matching:
            tallies[p]['cross']+=1
            if min(even)>=22:tallies[p]['both']+=1
    print(k,tallies)
