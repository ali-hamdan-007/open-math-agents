"""Exact conditional census of source leaves at five target primes and 5."""
from fractions import Fraction as Q
from math import prod
from pathlib import Path

import verify_h3_card_seven_sources as seven

targets=seven.targets
capacity=seven.capacity
ratio=capacity.ratio


def source_cases(p,fixed):
    """Return separate corrections conditional on e_p=2 or e_p>2."""
    roots=tuple(q for q in targets.get(p,()) if q not in fixed)
    conditional2=1/(1+seven.loss(p,2,roots))
    choices=[ratio(p,4)]
    if p%3==1:
        choices.append(ratio(p,3)/(1+seven.loss(p,3,roots)))
    return (conditional2,max(choices))


def joint(fixed,b,remaining):
    ordinary=capacity.tail.bound(fixed,b,remaining)
    fives=tuple(q for q in (19,79,199,499) if q not in fixed)
    # Each of these core factors occurs only once.
    actors=tuple(p for p in fixed if p in targets or p%5 in (2,3))
    terms={p:source_cases(p,fixed) for p in actors}
    cases=[]
    for budget in (2,4):
        table=[Q(1)]*(budget+1)
        for p in actors:
            regular,elevated=terms[p]
            cost=seven.valuation(p*p+1,5)
            new=[]
            for j in range(budget+1):
                v=elevated*table[j]
                if j>=cost:v=max(v,regular*table[j-cost])
                new.append(v)
            table=new
        tail13=Q(1,51) if budget==2 and 7 in fixed and 13 not in fixed else Q(0)
        best=max(table[budget-j]/(1+seven.loss(5,j,fives)+tail13) for j in range(budget+1))
        cases.append(ordinary*ratio(5,budget)*best)
    cases.append(ordinary*ratio(5,6)*prod(max(terms[p]) for p in actors))
    return cases


if __name__=='__main__':
    b,r=257,0
    fixed=seven.old_barrier
    lines=Path('h3_card_seven_sources_26.txt').read_text().splitlines()
    for line in lines:
        if line.startswith('barrier'):
            fixed=tuple(map(int,line.split(';')[0].split()[1:]))
            break
    old=seven.independently_corrected(fixed,b,r)
    new=joint(fixed,b,r)
    assert all(x<=y for x,y in zip(new,old))
    print(fixed)
    print('five separate target groups',list(map(capacity.tail.base.ceil12,old)))
    print('joint exact capacity',list(map(capacity.tail.base.ceil12,new)))
