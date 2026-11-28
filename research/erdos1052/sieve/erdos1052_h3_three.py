from fractions import Fraction as F
from functools import cache
from math import prod
from sympy import isprime, primerange
import argparse

CORE = (3, 5, 7, 19, 31, 223, 991, 1783)
USED = frozenset((3,5,7,31,223))
ROOTS = (59649589127497217, 5704689200685129054721)
C = prod(F(p+1,p) for p in CORE)
ONE = F(1)
# The set of possible small simple primes ignores incoming odd valuations
# except those of CORE already consumed inside CORE.
def candidates(r, limit):
    assert limit < min(ROOTS)
    max_u=(limit+1)//2
    pool = frozenset(CORE) - USED
    out = {}
    while True:
        ns=sorted(pool)
        new={}
        def rec(u, children, start):
            if 2*u-1 > limit:
                return
            qplus=2*u
            while qplus <= limit+1:
                q=qplus-1
                if q>=1899 and q%3==1 and q!=r and q not in out and q not in new and isprime(q):
                    new[q]=children
                qplus*=2
            for i in range(start,len(ns)):
                if u*ns[i]>max_u:
                    break
                rec(u*ns[i], children | {ns[i]}, i+1)
        rp=1
        while rp <= max_u:
            rec(rp, frozenset(), 0)
            rp*=r
        if not new:
            return sorted(out.items())
        out.update(new)
        pool = pool | new.keys()

def tail_bound(r, limit, small_count):
    # Every path crossing from a high simple prime into the small subset
    # contributes < 1 + 2/limit. There are at most small_count such paths.
    anchors = (ONE+F(2,limit))**small_count
    # Per odd-part fiber, the high leaves have q+1 growing by factors of >=4.
    # This includes the Mersenne fiber since all Mersenne exponents >2 are odd.
    # Generic path weight is (q+1)/(q-1)=1+2/(q-1). For q>B,
    # sum <= 8/(3*B) because q_i-1 >= B*4^i.
    j=0
    rp=1
    while rp <= (limit+1)//2:
        j+=1
        rp*=r
    # For remaining r powers u>=rp, q_i+1 >=2*u*4^i, so q_i-1 >=
    # (2-2/rp)*u*4^i and sum <= (4/3)/(1-1/rp) * sum 1/u.
    tail_r=F(4,3)*F(r,r-1)*F(1,rp-1)
    # For u involving either enormous mandatory repeated prime, discard the
    # truncation and use sum <= (4/3)/(1-1/min(ROOTS)) * sum 1/u.
    p,q=ROOTS
    tail_big=F(4,3)*F(p,p-1)*F(r,r-1)*(F(p,p-1)*F(q,q-1)-1)
    x=j*F(8,3*limit)+tail_r+tail_big
    assert x<1
    return anchors/(1-x)

def survives(r,limit):
    cands=candidates(r,limit)
    # Overestimate every unfinished path, including a crossing per candidate.
    tail=tail_bound(r,limit,len(CORE)+len(cands))
    krbig=prod(1+F(1,p**2) for p in ROOTS)*(ONE+F(1,2**128))
    upper, case_edges=0,[]
    check=[]
    # For exponent 2, the smallest repeated prime contributes exactly.
    # For exponent >=3, allow every multiplier between 1 and 1+r^(-3).
    for lo,hi in [(1+F(1,r*r),1+F(1,r*r)),(ONE,1+F(1,r**3))]:
        primes=list(cands)
        suffix=[ONE]*(len(primes)+1)
        for i in range(len(primes)-1,-1,-1):
            p,_=primes[i]
            suffix[i]=suffix[i+1]*(1+F(1,p))
        def dfs(i, chosen, used, abund):
            if abund*lo >= 2:
                return
            if abund*suffix[i]*hi*tail*krbig < 2:
                return
            if i==len(primes):
                check.append((tuple(sorted(chosen-set(CORE))),float(2/(abund*lo)-1)))
                return
            p,cs=primes[i]
            dfs(i+1,chosen,used,abund)
            if cs <= chosen and cs.isdisjoint(used):
                dfs(i+1,chosen|{p},used|cs,abund*(1+F(1,p)))
        dfs(0,set(CORE),set(USED),C)
    return len(cands),check

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('limit',type=int)
    ap.add_argument('p',type=int,nargs='*')
    args=ap.parse_args()
    survivors=total=0
    for r in args.p or primerange(3151,12501):
        m,sur=survives(r,args.limit)
        total+=1
        if sur:
            print(r,m,len(sur),sur[:3],flush=True)
            survivors+=1
    print('total',total,'survivors',survivors)
