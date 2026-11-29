"""Unrounded check of the multi-target leaf capacity and former size-24 barrier."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod
from pathlib import Path
from importlib.util import module_from_spec, spec_from_file_location

source = Path(__file__).with_name("verify-h3-card-capacity-exact.py")
spec = spec_from_file_location("capacity",source)
capacity = module_from_spec(spec)
spec.loader.exec_module(capacity)


def v5(n):
    c=0
    while n%5==0:
        c+=1
        n//=5
    return c


def mixed_corrected(fixed,b,remaining):
    ordinary = capacity.tail.bound(fixed,b,remaining)
    leaves = [q for q in (19,79,199,499) if q not in fixed]
    primes = [p for p in fixed if p%5 in (2,3)]
    costs = {p:v5(p*p+1) for p in primes}
    factors = {p:capacity.ratio(p,4 if p%3==2 else 3) for p in primes}
    all_product=prod(factors.values())
    all_mass=sum(Q(1,q) for q in leaves)
    forced13 = Q(1,51) if 7 in fixed and 13 not in fixed else 0
    cases = []
    for e5 in (2,4):
        best=0
        for k in range(min(4,len(primes))+1):
            for paid in combinations(primes,k):
                cost=sum(costs[p] for p in paid)
                if cost>e5:continue
                product=all_product/prod(factors[p] for p in paid)
                for h in range(len(leaves)+1):
                    for kept in combinations(leaves,h):
                        if sum(v5(q+1) for q in kept)>e5-cost:continue
                        missing=all_mass-sum(Q(1,q) for q in kept)
                        denominator=1+missing+(forced13 if e5==2 else 0)
                        best=max(best,product/denominator)
        cases.append(ordinary*capacity.ratio(5,e5)*best)
    cases.append(ordinary*capacity.ratio(5,6))
    return max(cases),cases

targets = {
    7: (13, 97, 139, 223, 349),
    11: (43, 109, 241, 439, 967),
    17: (67, 271, 577, 1087, 1699),
    19: (37, 151, 379, 607, 2887),
    23: (229, 367, 919, 1471, 4231),
}
old_barrier=(7,11,17,23,29,37,41,47,53,59,61,71,83,89,101,103,107,113,131,137,149,157)


def valuation(x, p):
    count = 0
    while x % p == 0:
        count += 1
        x //= p
    return count


def check_leaves():
    all_roots=set()
    for p, group in targets.items():
        for q in group:
            assert q not in all_roots
            all_roots.add(q)
            assert q>p and capacity.tail.base.prime(q) and q%6==1 and q+1<=100000
            d=q+1
            assert valuation(d,p)>0
            for r in (2,5,p):
                d//=r**valuation(d,r)
            assert d==1


def loss(p,cap,roots):
    mass = sum((Q(1,q) for q in roots),Q())
    possible = (sum((Q(1,q) for q in kept),Q())
                for n in range(len(roots)+1) for kept in combinations(roots,n)
                if sum(valuation(q+1,p) for q in kept)<=cap)
    return mass-max(possible)


def independently_corrected(fixed,b,remaining):
    baseline=capacity.tail.bound(fixed,b,remaining)
    _,old=mixed_corrected(fixed,b,remaining)
    correction=Q(1)
    for p, group in targets.items():
        if p in fixed:
            roots=tuple(q for q in group if q not in fixed)
            options=[capacity.ratio(p,4)]
            for e in (2,3):
                if p%3==2 and e==3: continue
                options.append(capacity.ratio(p,e)/(1+loss(p,e,roots)))
            correction*=max(options)
    gain13=Q(1,51) if 7 in fixed and 13 not in fixed else Q()
    leaves=tuple(q for q in (19,79,199,499) if q not in fixed)
    cases=[]
    for index,e in enumerate((2,4)):
        den=1+loss(5,e,leaves)+(gain13 if e==2 else 0)
        cases.append(min(old[index],baseline*capacity.ratio(5,e)*correction/den))
    cases.append(old[2]*correction)
    return cases


def main():
    check_leaves()
    ceil=capacity.tail.base.ceil12
    _,old=mixed_corrected(old_barrier,257,0)
    elementary=[*old[:2],old[2]*capacity.ratio(7,3),old[2]/(1+Q(1,97))]
    assert max(elementary)<2 and old[2]>2
    print('elementary cases',list(map(ceil,elementary)))
    forced_exponents={53:281,89:233,103:1061,113:1277,137:1877,149:653}
    for p,q in forced_exponents.items():
        assert capacity.tail.base.prime(q) and q%3==2 and q%96!=65
        assert q not in old_barrier and (p*p+1)%q==0
    assert (47**2+1)%13==0 and (83**2+1)%13==0
    assert 17**2+1==2*5*29 and 41**2+1==2*29**2
    base_factor=prod(capacity.ratio(p,4 if p%3==2 else 3)
                     for p in (47,83,*forced_exponents))
    restricted=[old[2]/(1+Q(1,51))]
    restricted.extend(old[2]*base_factor*capacity.ratio(p,4) for p in (17,29,41))
    assert max(restricted)<2
    print('repeated successor cases',list(map(ceil,restricted)))
    print('five-target cases',list(map(ceil,independently_corrected(old_barrier,257,0))))
    record=Path(__file__).with_name("h3-card24-source-balance.txt")
    region,upper=record.read_text().strip().split("; upper ")
    counters,row=region.split(" max_closed")
    stats=dict(field.split("=") for field in counters.split())
    assert (stats["card"],stats["closed"],stats["leaves"])==("24","1","15124057")
    fixed=tuple(map(int,row.split()))
    cases=independently_corrected(fixed,int(stats["tail_start"]),int(stats["remaining"]))
    assert max(cases)<=Q(int(upper.split("/")[0]),10**12)<2
    print("size-24 maximal closed region",list(map(ceil,cases)))


if __name__=='__main__':
    main()
