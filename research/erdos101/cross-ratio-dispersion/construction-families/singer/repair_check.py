from itertools import combinations
from math import isqrt,comb
from collections import Counter
from repair import singer
for p,s in [(2,4),(17,1),(19,1),(23,1)]:
 q=p**s;v=q*q+q+1; D=singer(p,s); K=isqrt((169*v-1)//37)
 minrem=v
 for t in range(v):
  A=D|{(t-d)%v for d in D};r=K-len(A)
  counts=Counter((a+b)%v for a,b in combinations(A,2))
  short=[x for x in range(v) if counts[x]<2]
  scores=Counter((x-a)%v for x in short for a in A)
  top=sorted((score for x,score in scores.items() if x not in A),reverse=True)[:r]
  minrem=min(minrem,sum(2-counts[x] for x in short)-sum(top)-comb(r,2))
 print(q,v,K,minrem,flush=True)
