"""Independent exact component/leaf and budget-allocation replay for cross-valuation bounds."""
import argparse
import itertools
import math
import subprocess
from fractions import Fraction as Q
from pathlib import Path

from importlib.util import module_from_spec, spec_from_file_location

source = Path(__file__).with_name("verify-h3-card-source-balance.py")
spec = spec_from_file_location("seven", source)
seven = module_from_spec(spec)
spec.loader.exec_module(seven)

RATIO = seven.capacity.ratio
TRACKED = {139:(7,1),349:(7,2),109:(11,1),439:(11,1),
           1699:(17,2),379:(19,1),229:(23,1),919:(23,1)}
FIVE = (19,79,199,499)
PRECISION = 10**12


def subsets(pool, maximum=None):
    cap=len(pool) if maximum is None else min(maximum,len(pool))
    for n in range(cap+1):
        yield from itertools.combinations(pool,n)


def subbudgets(slots,amount):
    """Yield every exact allocation of amount across slots."""
    if slots==1:
        yield (amount,)
    else:
        for first in range(amount+1):
            for rest in subbudgets(slots-1,amount-first):
                yield (first,*rest)


def row(p, fixed):
    roots=tuple(q for q in seven.targets[p] if q not in fixed)
    low=[Q(0)]*5
    high=Q(0)
    for kept in subsets(roots):
        own=sum(seven.valuation(q+1,p) for q in kept)
        shared=sum(TRACKED[q][1] for q in kept if q in TRACKED)
        omitted=sum((Q(1,q) for q in roots if q not in kept),Q(0))
        for level in (2,3,4):
            if level==3 and p%3==2: continue
            if level<4 and own>level: continue
            cost=shared+(seven.valuation(p*p+1,5) if level==2 else 0)
            factor=RATIO(p,level)/(1+omitted)
            high=max(high,factor)
            for budget in range(cost,5):
                low[budget]=max(low[budget],factor)
    return low,high


def regular_row(fixed):
    candidates=tuple(p for p in fixed if p not in seven.targets and p%5 in (2,3))
    reset={p:RATIO(p,4 if p%3==2 else 3) for p in candidates}
    scores=[Q(0)]*5
    for paid in subsets(candidates, 4):
        cost=sum(seven.valuation(p*p+1,5) for p in paid)
        factor=math.prod((reset[p] for p in candidates if p not in paid),start=Q(1))
        for j in range(cost,5):
            scores[j]=max(scores[j],factor)
    return scores


def exact(fixed,b,remaining):
    V=seven.capacity.tail.bound(fixed,b,remaining)
    active=[row(p,fixed) for p in seven.targets if p in fixed]
    groups=[low for low,_ in active]+[regular_row(fixed)]
    A=tuple(q for q in FIVE if q not in fixed)
    cases=[]
    for budget in (2,4):
        tail=Q(1,51) if budget==2 and 7 in fixed and 13 not in fixed else 0
        best=Q()
        for kept in subsets(A):
            used=sum(seven.valuation(q+1,5) for q in kept)
            if used>budget: continue
            lost=sum((Q(1,q) for q in A if q not in kept),Q())
            best_groups=max(math.prod(g[j] for g,j in zip(groups,shares))
                            for shares in subbudgets(len(groups),budget-used))
            best=max(best,best_groups/(1+tail+lost))
        cases.append(V*RATIO(5,budget)*best)
    cases.append(V*RATIO(5,6)*math.prod(high for _,high in active))
    return cases


def check_rows():
    seven.check_leaves()
    assert set(FIVE).isdisjoint(q for group in seven.targets.values() for q in group)
    cross={q:(p,seven.valuation(q+1,5)) for p,g in seven.targets.items() for q in g
           if (q+1)%5==0}
    assert TRACKED==cross


def check_region(label,fixed,start,remaining,exe=None,upper=None):
    cases=exact(fixed,start,remaining)
    ceilings=[seven.capacity.tail.base.ceil12(x) for x in cases]
    print(label,'case ceilings /10^12',*ceilings)
    if upper is not None: assert max(ceilings)<=upper
    if exe:
        cmd=[exe,str(start),str(remaining),*map(str,fixed)]
        run=subprocess.run(cmd,capture_output=True,text=True)
        assert run.returncode in (0,1),run
        directed=list(map(int,run.stdout.splitlines()[0].split()[3:]))
        print(label,'C++ ceilings /10^12',*directed)
        assert len(directed)==3
        assert all(e<=d for e,d in zip(ceilings,directed)),(ceilings,directed)
        assert max(directed)-max(ceilings)<50000
    return max(cases)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--probe',metavar='CXX_BINARY')
    parser.add_argument('--output',type=Path)
    options=parser.parse_args()
    check_rows()
    if options.probe:
        tests=[(tuple(sorted((*seven.old_barrier,151,167,173))),257,0),
               ((7,11,23,29,31,37,41,53,67,71,83,89,113,131),149,10),
               ((7,11,13,17,19,23,37,43,67,97,109,139,229,349,379,439,919,1699),1783,2),
               ((7,11,17,19,23,79,151,199,499),509,2),
               ((11,17,23,67,109,229),233,3)]
        for i,region in enumerate(tests):
            check_region(f'probe {i+1}',*region,exe=options.probe)
    if options.output:
        for line in options.output.read_text().splitlines():
            before,upper=line.split('; upper ')
            upper=int(upper.split('/')[0])
            if before.startswith('barrier'):
                fixed=tuple(int(x) for x in before.split()[1:])
                V=check_region('surviving tuple',fixed,257,0,options.probe,upper)
                assert V>=2
            else:
                stats,row=before.split(' max_closed')
                attrs=dict(x.split('=') for x in stats.split())
                fixed=tuple(int(x) for x in row.split())
                V=check_region('maximum closed region',fixed,int(attrs['tail_start']),
                               int(attrs['remaining']),options.probe,upper)
                assert V<2


if __name__=='__main__':
    main()
