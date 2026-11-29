"""Independent exact branch reconstruction by enumerating occupied suppliers."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod
from pathlib import Path
from importlib.util import module_from_spec, spec_from_file_location

path = Path(__file__).with_name('verify_h3_card_capacity_exact.py')
spec = spec_from_file_location('capacity',path)
capacity = module_from_spec(spec)
spec.loader.exec_module(capacity)


def v5(n):
    c=0
    while n%5==0:
        c+=1
        n//=5
    return c


def corrected(fixed,b,remaining):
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


if __name__ == '__main__':
    rows=[('former size 24 barrier',(7,11,17,23,29,37,41,47,53,59,61,71,83,89,101,103,107,113,131,137,149,151),257,0)]
    path=Path(__file__).with_name('h3_card_mixed_budget_output.txt')
    for line in path.read_text().splitlines():
        left,upper=line.split('; upper ')
        if left.startswith('barrier'):
            rows.append(('barrier',tuple(map(int,left.split()[1:])),257,0))
        else:
            header,fs=left.split(' max_closed')
            info=dict(x.split('=') for x in header.split())
            if info['closed']=='1':rows.append(('size '+info['card'],tuple(map(int,fs.split())),int(info['tail_start']),int(info['remaining'])))
    for label,fixed,b,remaining in rows:
        v,cs=corrected(fixed,b,remaining)
        assert (v>=2)==(label=='barrier')
        print(label, 'case ceilings e5=2,4,>=6:', [capacity.tail.base.ceil12(x) for x in cs])
