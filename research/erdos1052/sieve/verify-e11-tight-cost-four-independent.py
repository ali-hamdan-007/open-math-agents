"""Replay the cost-four exclusion for the one-sided abundance window of width 2^-105."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import isqrt, prod

BASE = {5,11,19,31}
BAN = {3,7,17,67,83,331,661}
LOW = F(6561,4096)-F(1,2**105)
HIGH = F(6561,4096)
CUTOFF = 2**165

@cache
def prime(n):
    # Any composite passing these tests is admitted as a possible vertex.
    # Every rejection is a divisor or strong Fermat compositeness witness.
    if n<2:return False
    for r in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%r==0:return n==r
    d=n-1
    v=0
    while d%2==0:
        d//=2
        v+=1
    for base in (2,3,5,7,11):
        x=pow(base,d,n)
        if x in (1,n-1):continue
        for step in range(1,v):
            x=x*x%n
            if x==n-1:break
        else:return False
    return True

def cost(p):
    e, n = 0, p+1
    while n%3 == 0:
        n //= 3
        e += 1
    return e

def cap(p):
    return F(p+1,p-1)

def possible(holes, t, threshold, excluded, cutoff):
    rows = []
    for size in range(len(holes)+1):
        for W in combinations(holes,size):
            v=prod(W)
            for c in range(t+1):
                n=2*3**c*v
                while n-1<=cutoff:
                    p=n-1
                    if p>=threshold and p not in excluded and prime(p):
                        rows.append((p, W[0] if W else 0, c))
                    n*=2
    return sorted(rows)

def certify(budget,banned,root=BASE,extra_ban=frozenset(),blocked=frozenset()):
    count=Counter()
    def visit(K, lower):
        count['nodes']+=1
        r=prod((F(p+1,p) for p in K),start=F(1))
        if r>HIGH:
            count['over']+=1
            return
        t=budget-sum(map(cost,K))
        if t<0:
            count['overcost']+=1
            return
        assert r < HIGH
        gap=HIGH-r
        at_least=(r.numerator*gap.denominator+r.denominator*gap.numerator-1)//(r.denominator*gap.numerator)
        lower=max(lower,at_least)
        holes=tuple(sorted(q for q in K if q not in blocked and all((p+1)%q for p in K)))
        cutoff = CUTOFF if r >= LOW else min(CUTOFF, max(100, int(8*(len(holes)+t+5)*r/(LOW-r))))
        rows=possible(holes,t,lower,BAN | banned | K | extra_ban, cutoff)
        fallback=max(lower,cutoff+1)
        f={q:fallback for q in holes}
        paid=fallback
        mers=[]
        for p,h,c in rows:
            if h: f[h]=min(f[h],p)
            elif c: paid=min(paid,p)
            else: mers.append(p)
        md=1<<fallback.bit_length()
        bound=r*prod((cap(v) for v in f.values()),start=F(1))*cap(paid)**t
        bound*=prod(map(cap,mers),start=F(1))*F(md,md-4)
        if bound<LOW:
            count['under']+=1
            return
        if not rows:
            raise ValueError(('unclosed leaf',K,lower,r,bound))
        p=rows[0][0]
        visit(K|{p},p+1)
        visit(K,p+1)
    visit(root,5)
    return count

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled")
    print("cost-four exclusion", dict(certify(4, set())))
