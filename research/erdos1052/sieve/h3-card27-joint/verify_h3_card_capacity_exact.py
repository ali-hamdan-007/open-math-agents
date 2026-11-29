"""Unrounded replay for size regions with a forced-13 saving and valuation capacity."""

from fractions import Fraction as Q
from itertools import combinations
from math import prod
from pathlib import Path
from importlib.util import module_from_spec, spec_from_file_location

source = Path(__file__).with_name('verify_h3_card_tail_exact.py')
if not source.exists():
    source = source.with_name('verify-h3-card-tail-exact.py')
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
    # Read the exhaustive checker's output and recompute the recorded regions.
    for line in Path(__file__).with_name('h3_card_capacity_output.txt').read_text().splitlines():
        left, upper = line.split('; upper ')
        if left.startswith('barrier'):
            fixed = tuple(map(int,left.split()[1:]))
            value,cases = corrected_bound(fixed,257,0)
            assert value >= 2
            label = 'barrier'
        else:
            headers, fixed_string = left.split(' max_closed')
            info = dict(part.split('=') for part in headers.split())
            if info['closed'] == '0':
                continue
            fixed = tuple(map(int,fixed_string.split()))
            value,cases = corrected_bound(fixed,int(info['tail_start']),int(info['remaining']))
            assert value < 2
            label = 'size '+info['card']
        upper_num = int(upper.split('/')[0])
        assert value <= Q(upper_num,10**12)
        print(label, 'exact case ceilings /10^12', [tail.base.ceil12(x) for x in cases])

    barrier = (7,11,17,23,29,37,41,47,53,59,61,71,83,89,101,103,107,113,131,137,149,167)
    value, cases = corrected_bound(barrier,257,0)
    assert value > 2 and max(cases[1:]) < 2
    print('size 24 explicit fixed obstruction:',[tail.base.ceil12(x) for x in cases])
