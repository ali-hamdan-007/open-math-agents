import sympy as s
from itertools import combinations
from collections import Counter
import numpy as np
best=(float('inf'),)
tot=Counter()
for p0 in s.primerange(3,2004):
 p=int(p0)
 for h in s.divisors(p-1):
  ix=(p-1)//h
  for l in [1,2,3]:
   for z in [0,1]:
    k=h*l+z
    if l>ix or k<=20 or k*(k-1)<4*p or 37*k*k>=169*p: continue
    g=int(s.primitive_root(p)); cs=[tuple(pow(g,(q+i*ix),p) for i in range(h)) for q in range(ix)]
    seen=set(); a,b=np.triu_indices(k,1)
    for tail in combinations(range(1,ix),l-1):
     ind=(0,*tail)
     if ind in seen: continue
     for j in ind: seen.add(tuple(sorted((x-j)%ix for x in ind)))
     A=np.array([x for q in ind for x in cs[q]]+[0]*z)
     counts=np.bincount((A[a]+A[b])%p,minlength=p)
     best=min(best,(int((counts<2).sum()),p,k,h,ind,z)); tot[l]+=1
print(tot,best)
