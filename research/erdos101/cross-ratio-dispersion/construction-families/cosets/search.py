"""Exhaust prime-field coset unions that can beat 169/37 with k>20."""
from collections import Counter
from itertools import combinations
from math import isqrt
import sys

def prime(n):
    return n >= 2 and all(n % d for d in range(2,isqrt(n)+1))

def primitive(p):
    factors = [q for q in range(2,p) if (p-1)%q == 0 and prime(q)]
    return next(g for g in range(1,p) if all(pow(g,(p-1)//q,p)!=1 for q in factors))

def search(bound):
    totals=Counter()
    best=None
    for p in range(3,bound+1,2):
        if not prime(p): continue
        jobs=[]
        for h in range(1,p):
            if (p-1)%h: continue
            for length in (1,2,3):
                for zero in (0,1):
                    k=h*length+zero
                    if k<=20 or k*(k-1)<4*p or 37*k*k>=169*p: continue
                    jobs.append((h,length,zero))
        if not jobs: continue
        g=primitive(p)
        for h,length,zero in jobs:
            index=(p-1)//h
            if length>index: continue
            cosets=[[pow(g,i+index*j,p) for j in range(h)] for i in range(index)]
            for others in combinations(range(1,index),length-1):
                indices=(0,)+others
                # Multiplication by a nonzero scalar rotates the selected cosets.
                if any(tuple(sorted((i-j)%index for i in indices))<indices for j in indices): continue
                anchors=[x for i in indices for x in cosets[i]]+([0] if zero else [])
                aset=set(anchors)
                # Count one target per H-orbit, including zero.
                counts=[sum((t-a)%p in aset and (t-a)%p!=a for a in anchors)//2
                        for t in [0]+[c[0] for c in cosets]]
                bad=int(counts[0]<2)+h*sum(x<2 for x in counts[1:])
                totals[length]+=1
                row=(bad,p,len(anchors),h,indices,zero)
                if best is None or row<best: best=row
                if not bad:print('witness',row,sorted(anchors))
    print('orbit counts',dict(sorted(totals.items())))
    print('minimum uncovered or singly covered residues',best)
if __name__=='__main__':search(int(sys.argv[1]) if len(sys.argv)>1 else 2003)
