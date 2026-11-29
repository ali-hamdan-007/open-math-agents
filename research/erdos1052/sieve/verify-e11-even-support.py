"""Exact prime-chain exclusion tree for low ternary cost in the paired Fermat branch."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import isqrt, prod

BASE = {5,11,19,31}
BAN = {3,7,17,67,83,331,661}
LOW = F(6561,4096)-F(1,2**50)
HIGH = F(6561,4096)+F(1,2**50)
CUTOFF = 10_000_000

@cache
def prime(n):
    return n == 2 or n > 2 and n%2 == 1 and all(n%d for d in range(3,isqrt(n)+1,2))

def cost(p):
    e, n = 0, p+1
    while n%3 == 0:
        n //= 3
        e += 1
    return e

def cap(p):
    return F(p+1,p-1)

def possible(holes, t, threshold, excluded):
    rows = []
    for size in range(len(holes)+1):
        for W in combinations(holes,size):
            v=prod(W)
            for c in range(t+1):
                n=2*3**c*v
                while n-1<=CUTOFF:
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
        rows=possible(holes,t,lower,BAN | banned | K | extra_ban)
        fallback=max(lower,CUTOFF+1)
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

if __name__=='__main__':
    if not __debug__:raise SystemExit('run without -O')
    for budget,absent in [(4,23),(3,37),(3,43),(3,61),(3,127)]:
        rows=certify(budget,{absent})
        print(f'budget {budget}, absent {absent}:',dict(rows))
    rows=certify(4,set(),BASE|{23},blocked={11,23})
    print('budget 4, 11 and 23 present with no successor supplier:',dict(rows))
