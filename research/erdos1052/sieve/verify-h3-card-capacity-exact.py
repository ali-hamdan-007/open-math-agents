"""Unrounded replay for size regions with a forced-13 saving and valuation capacity."""

from fractions import Fraction as Q
from itertools import combinations
from math import prod
from pathlib import Path
from importlib.util import module_from_spec, spec_from_file_location

source = Path(__file__).with_name('verify-h3-card-tail-exact.py')
spec = spec_from_file_location('card_tail',source)
tail = module_from_spec(spec)
spec.loader.exec_module(tail)


def ratio(p, e):
    return (1 + Q(1,p**e)) / (1 + Q(1,p*p))


def capacity_loss(eligible):
    costs = {19:1, 79:1, 199:2, 499:3}
    total = sum(Q(1,q) for q in eligible)
    kept = max(sum(Q(1,q) for q in subset) for k in range(len(eligible)+1)
               for subset in combinations(eligible,k) if sum(costs[q] for q in subset) <= 2)
    return total-kept


def corrected_bound(fixed, b, remaining):
    ordinary = tail.bound(fixed,b,remaining)
    if 7 not in fixed:
        return ordinary,(ordinary,)
    eligible = [q for q in (19,79,199,499) if q not in fixed]
    forced13 = 0 if 13 in fixed else Q(1,51)
    proof1 = ordinary*ratio(5,4)
    proof2 = ordinary*ratio(7,3)/(1+forced13+capacity_loss(eligible))
    corrections = prod(ratio(p,3) for p in fixed if p!=7 and p%5 in (2,3))
    proof3 = ordinary*corrections/(1+forced13+sum(Q(1,q) for q in eligible))
    return max(proof1,proof2,proof3), (proof1,proof2,proof3)


if __name__ == '__main__':
    regions = [
        ((7,11,17,23,37,53,61,83,89,103,107,131),151,7,1999999970452),
        ((7,11,13,17,23,29,37,41,53,61,71,83,107,151),167,6,1999999998304),
    ]
    for card,(fixed,b,remaining,integer_ceiling) in enumerate(regions,21):
        value,cases = corrected_bound(fixed,b,remaining)
        assert value <= Q(integer_ceiling,10**12) < 2
        print('size',card,'exact case ceilings /10^12',[tail.base.ceil12(x) for x in cases])
