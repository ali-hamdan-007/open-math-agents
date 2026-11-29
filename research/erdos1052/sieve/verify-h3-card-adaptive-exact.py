"""Exact Fraction replay at the tightest adaptive regions and its first barrier."""

from fractions import Fraction as Q
from math import prod
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

source = Path(__file__).with_name('verify-h3-card-tail-exact.py')
spec = spec_from_file_location('chain_tail',source)
tail = module_from_spec(spec)
spec.loader.exec_module(tail)


def ratio(p, e):
    return (1 + Q(1,p**e)) / (1 + Q(1,p*p))


def corrected_bound(fixed, b, remaining):
    ordinary = tail.bound(fixed,b,remaining)
    if 7 not in fixed:
        return ordinary, (ordinary,)
    absent = [q for q in (19,79,199,499) if q not in fixed]
    discount = sum(Q(1,q) for q in absent)
    corrections = prod(ratio(p,3) for p in fixed if p != 7 and p % 5 in (2,3))
    cases = (ordinary*ratio(5,4), ordinary*ratio(7,3), ordinary*corrections/(1+discount))
    return max(cases), cases


if __name__ == '__main__':
    rows = [
        ((7,11,13,17,19,23,29,47,53,71),103,7),
        ((7,11,17,23,29,37,41,53,59,71,109,131,137,149),151,4),
        ((7,11,17,23,29,37,41,47,53,59,61,71,83,89,101,103,107,113,131),137,0),
    ]
    for i,row in enumerate(rows):
        value,cases=corrected_bound(*row)
        assert (value > 2) == (i == 2)
        print(f'card={i+19} case ceilings /10^12: {[tail.base.ceil12(x) for x in cases]}')
