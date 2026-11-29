"""Refine the scalar bounds using all odd factors of a candidate simple p+1.

See PROOF.md. This is an independent second stage for failing profiles.
"""
from functools import cache
from itertools import combinations
from math import isqrt, prod
from fractions import Fraction as F
import support_certificate as sc
import sys

@cache
def fixed_factors():
    # Odd factors of candidates p+1; all of them are smaller than p.
    spf=list(range(sc.LIMIT+2))
    for q in range(2,isqrt(sc.LIMIT+1)+1):
        if spf[q]==q:
            for i in range(q*q,sc.LIMIT+2,q):
                if spf[i]==i:spf[i]=q
    rows=[]
    for p in range(7,sc.LIMIT+1,6):
        if not sc.prime[p] or p%5==4:continue
        m=p+1
        while not m%2:m//=2
        factors=[]
        while m>1:
            q=spf[m]; m//=q; repeated=False
            while m%q==0:m//=q;repeated=True
            factors.append((q,repeated))
        rows.append((p,tuple(factors)))
    return rows

def refined_bound(R, forced=(), absent=(), fixed=(), minimum=()):
    small=set(R)-{sc.WILDCARD}
    wild=sc.WILDCARD in R
    forced=set(forced); absent=set(absent); fixed=dict(fixed); minimum=dict(minimum)
    def could_repeat(q):return q in small or (wild and q>sc.SMALL)
    budget={}
    force_simple=set()
    charge={}
    impossible=False
    def include(p):
        nonlocal impossible
        if p in force_simple:return
        force_simple.add(p)
        if p in small or p in absent or p%3!=1 or p%5==4:
            impossible=True;return
        take_component(p,p+1)
    def take_component(p,x):
        nonlocal impossible
        while x%2==0:x//=2
        d=3
        while d<=x:
            if d*d>x:d=x
            h=0
            while x%d==0:x//=d;h+=1
            if h:
                if d in (3,5):impossible=True;return
                if could_repeat(d):
                    if d in fixed:
                        budget[d]=budget.get(d,0)+h
                        if budget[d]>fixed[d]:impossible=True;return
                else:
                    if h>1 or d in charge and charge[d]!=p:impossible=True;return
                    charge[d]=p;include(d)
            d+=2
    for r,e in fixed.items():take_component(r,r**e+1)
    for q in forced:include(q)
    if impossible:return 0
    allowed=bytearray(sc.LIMIT+1)
    for p,odd in fixed_factors():
        if p not in small and p not in absent and all((q not in charge or charge[q]==p) and (p in force_simple or q not in fixed or budget.get(q,0)+1+int(b)<=fixed[q]) and (could_repeat(q) or (allowed[q] and not b)) for q,b in odd):
            allowed[p]=1
    @cache
    def W(q):
        m=2; best=0
        while True:
            p=m*q-1; tail=sc.rounded(2,p-1)
            if tail<=best or p>sc.LIMIT:return sc.log_upper(q)+max(best,tail)
            if allowed[p]:best=max(best,W(p))
            m+=6

    @cache
    def roots(u):
        j=1 if u%3==1 else 2; v=0
        while (q:=(1<<j)*u-1)<=sc.LIMIT:
            if allowed[q]:v+=W(q)
            j+=2
        return v+sc.rounded(8,3*((1<<j)*u-2))

    def contribution(rs):
        M=prod(rs);c=F(4*M,3*(M-1));whole=c/prod(r-1 for r in rs)
        if sc.WILDCARD in rs or M>sc.ACTIVE:return sc.ceil_scaled(whole)
        v=0
        for u in sc.product_grid(rs):whole-=c/u;v+=roots(u)
        return v+sc.ceil_scaled(whole)

    a0=len(R)+8
    while a0%2==0 or a0%3==0:a0+=1
    v=roots(1)+sc.rounded(1,1<<a0)
    for r in R:v+=sc.log_upper(r**max(fixed.get(r,2),minimum.get(r,2),sc.smallest_exponent(r)))
    for i in range(1,len(R)+1):
        for rs in combinations(R,i):v+=contribution(rs)
    return v


def unresolved(s):return s*sc.LOG_LOWER.denominator>=sc.SCALE*sc.LOG_LOWER.numerator

if __name__=='__main__':
    for k in map(int,sys.argv[1:] or [4]):
        bad=[];worst=None;count=0;slow=0
        for R in sc.profiles(k):
            count+=1;s=sc.bound(R)
            if unresolved(s):slow+=1;s=refined_bound(R)
            if worst is None or s>worst[0]:worst=(s,R)
            if unresolved(s):bad.append((s,R))
        print('k',k,'profiles',count,'refined',slow,'max',worst,'unresolved',len(bad)); print(sorted(bad,reverse=True)[:60])
