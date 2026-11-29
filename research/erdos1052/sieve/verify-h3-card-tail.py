"""Exhaust finite H3 cardinals using Fraction products and downward-rounded discounts."""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from math import prod
from pathlib import Path
from importlib.util import spec_from_file_location, module_from_spec
import sys

basepath = Path(__file__).with_name('verify-h3-weighted-quarter-mass.py')
spec = spec_from_file_location('weighted_quarter', basepath)
base = module_from_spec(spec)
spec.loader.exec_module(base)

DISCOUNT_SCALE = 2**60
PRIMES = [p for p in range(7, 10000) if base.prime(p)]


@cache
def discounts(d):
    if d % 6 != 2:
        return 0, 0
    cap = base.BASE_CHAIN_BOUND / d
    p = d - 1
    usual = min(cap, base.chain_weight(p)) if p >= 13 and base.prime(p) else 0
    return int(DISCOUNT_SCALE * (cap - usual)), int(DISCOUNT_SCALE * cap)


@dataclass
class Prefix:
    smooth: tuple
    discount: int
    mass: Q
    signed: Q
    core: Q

    def add(self, p):
        extended = []
        extra_discount = 0
        for d in self.smooth:
            if d == p + 1:
                # The new repeated prime is now forbidden as a simple leaf.
                old, full = discounts(d)
                extra_discount += full - old
            h = d * p
            while h <= base.CUTOFF:
                extended.append(h)
                extra_discount += discounts(h)[0]
                h *= p
        return Prefix(self.smooth + tuple(extended), self.discount + extra_discount,
                      self.mass * Q(p, p - 1), self.signed * Q(p, p - base.chi(p)),
                      self.core * (1 + Q(1, p*p)))


@cache
def tail(i, remaining):
    least = PRIMES[i:i+remaining]
    assert len(least) == remaining
    dmin = 2 * (min(257, PRIMES[i]) if remaining else 257)
    c = Q(dmin, dmin-1) + Q(dmin, dmin-2)
    d = Q(257, 256) * prod(Q(p,p-1) for p in least)
    return c*(d-1), prod(1+Q(1,p*p) for p in least)


def main(card, all_tuples):
    smooth = tuple(2**i for i in range(base.CUTOFF.bit_length()))
    core = (1+Q(1,2**16)) * (1+Q(1,257**2))
    root = Prefix(smooth, sum(discounts(d)[0] for d in smooth), Q(1), Q(1), core).add(5)
    regions = 0
    worst = Q(0)
    survivors = 0
    common = None
    maximum = Q(0)
    largest = 0

    def visit(prefix, fixed, i, remaining):
        nonlocal regions, worst, survivors, common, maximum, largest
        parity = (prefix.mass+prefix.signed/3)/2
        fixed_weight = base.BASE_CHAIN_BOUND * parity - Q(prefix.discount, DISCOUNT_SCALE)
        while True:
            tail_mass, tail_core = tail(i, remaining)
            weight = fixed_weight + tail_mass*parity
            if 0 <= weight < 1:
                abundance = prefix.core * tail_core * base.exp_upper(weight)
                if abundance < 2:
                    regions += 1
                    worst = max(worst, abundance)
                    return True
            if remaining == 0:
                assert 0 <= weight < 1
                if all_tuples:
                    survivors += 1
                    common = set(fixed) if common is None else common.intersection(fixed)
                    maximum = max(maximum, abundance)
                    largest = max(largest, fixed[-1])
                    return True
                print('barrier', fixed, base.ceil12(abundance), flush=True)
                return False
            p = PRIMES[i]
            if not visit(prefix.add(p), (*fixed,p),i+1,remaining-1):
                return False
            i += 1

    result = visit(root, (), 0, card-2)
    print(f'card={card} traversed={result} closed_regions={regions} max_closed={base.ceil12(worst)}/10^12',flush=True)
    if all_tuples:
        print(f'survivors={survivors} common={sorted(common or set())} largest_prime={largest} max_surviving={base.ceil12(maximum)}/10^12',flush=True)


if __name__ == '__main__':
    for argument in sys.argv[1:]:
        if argument != "--all":
            main(int(argument), "--all" in sys.argv)
