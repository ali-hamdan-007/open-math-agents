"""Exact rational chain bounds for the sole repeated odd prime 257 branch."""
from fractions import Fraction as F
from itertools import count
from math import prod, isqrt
import sys

ORIGINAL = {3, 5, 7, 19, 31, 223}
BANNED = {13, 37, 61, 127, 151, 1783}
LIMIT = int(sys.argv[1]) if len(sys.argv)>1 else 100000

def factor_table(n):
    sieve = list(range(n+1))
    for k in range(2, isqrt(n)+1):
        if sieve[k] == k:
            for j in range(k*k,n+1,k):
                if sieve[j] == j:
                    sieve[j] = k
    return sieve

def candidates():
    spf = factor_table(LIMIT+1)
    deps = {}
    for p in range(3,LIMIT+1,2):
        if spf[p]!=p or p==257:
            continue
        if p not in ORIGINAL and (p in BANNED or p%3!=1):
            continue
        x = p+1
        while x%2==0:x//=2
        while x%257==0:x//=257
        ds=[]
        while x!=1:
            q=spf[x]
            if q not in deps or q in ds:break
            ds.append(q)
            x//=q
        if x==1:deps[p]=ds
    return deps

def large_leaf_tail():
    # Every leaf p has p+1=2^u 257^v, u>=1, v>=0.  Its whole
    # chain weight is <=2/(p-1). Above LIMIT this is <=C/(p+1).
    c=F(2*(LIMIT+1), LIMIT-1)
    b=1
    tail=F(0)
    while 2*b<=LIMIT+1:
        first=2*b
        while first<=LIMIT+1:first*=2
        tail+=2*c/first
        b*=257
    # Now the smallest u=1 already clears LIMIT+1 at every v.
    return tail+c*F(257,256*b)

def bound(deps,forced,excluded):
    core = prod(F(q+1,q) for q in forced)
    used = {q for p in forced for q in deps[p]}
    accessible = set(forced)
    allowed = []
    leaves = []
    parents = {q:[] for q in deps}
    for p,children in deps.items():
        if p in forced or p in excluded or core*(p+1)>=2*p:
            continue
        if any(q not in accessible or q in used for q in children):
            continue
        accessible.add(p)
        allowed.append(p)
        if not children:leaves.append(p)
        for q in children:parents[q].append(p)
    # Each simple q pays at most one ordinary parent p>q with q | p+1.
    # A chain crossing LIMIT visits p_i with p_i-1>=2^i*(LIMIT-1).
    leftover = F(2,LIMIT-1)
    w={}
    for q in reversed(allowed):
        w[q]=F(1,q)+max([leftover]+[w[p] for p in parents[q]])
    total=large_leaf_tail()+sum(w[q] for q in leaves)
    for q in forced-used:
        total+=max([leftover]+[w[p] for p in parents[q]])
    assert total<1
    # prod(1+1/p)<=1/(1-sum 1/p) when the sum is <1.
    return core*(1+F(1,2**24))*(1+F(1,257**32))/(1-total), total, allowed

if __name__=="__main__":
    deps=candidates()
    forced=set(ORIGINAL)
    while True:
        current,_,allowed=bound(deps,forced,set())
        print("forced",sorted(forced),"maximum scaled by 10^9 (ceiling)",-(-current*10**9//1),flush=True)
        if current<2:
            print("Complete exclusion");break
        new=False
        for p in allowed:
            upper,weight,_=bound(deps,forced,{p})
            if upper>=2:continue
            print("excluding",p,"gives ceiling", -(-upper*10**9//1),
                  "optional reciprocal sum ceiling per billion",-(-weight*10**9//1),flush=True)
            for q in deps[p]:assert q in forced
            forced.add(p)
            new=True
            break
        if not new:
            print("No single additional candidate forced by this bound");break
