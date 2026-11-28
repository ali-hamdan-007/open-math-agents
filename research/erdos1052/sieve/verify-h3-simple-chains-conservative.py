"""Conservative acceleration of verify-h3-simple-chains.py for larger sizes."""

from functools import cache
import importlib.util
from math import prod
from pathlib import Path
import sys

BASE = Path(__file__).with_name("verify-h3-simple-chains.py")
SPEC = importlib.util.spec_from_file_location("verify_h3_simple_chains", BASE)
assert SPEC is not None and SPEC.loader is not None
v = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(v)

SCALE = 1 << 64


@cache
def discounts(denominator):
    q = denominator - 1
    general = v.CHAIN_PER_DENOMINATOR / denominator
    full = int(SCALE * general)
    if q < 13 or not v.is_prime(q):
        return full, full
    parent = v.least_possible_simple_parent(q)
    improved = v.F(1, q) + v.F(2, parent - 1)
    partial = int(SCALE * max(v.F(0), general - improved))
    return full, partial


@cache
def fixed_weight(fixed):
    fixed_primes = (5, *fixed)
    excluded = set(p + 1 for p in fixed_primes)
    all_mass = prod(v.F(p, p - 1) for p in fixed_primes)
    signed_mass = prod(
        v.F(p, p - (1 if p % 3 == 1 else -1)) for p in fixed_primes
    )
    raw = v.CHAIN_PER_DENOMINATOR * (all_mass + signed_mass / 3) / 2
    reduction = sum(
        discounts(d)[0 if d in excluded else 1]
        for d in v.smooth_denominators((2, *fixed_primes))
        if d % 6 == 2
    )
    return raw - v.F(reduction, SCALE), all_mass


def main():
    v.fixed_prime_weight = fixed_weight
    for card in map(int, sys.argv[1:]):
        regions = []
        v.certify((), 7, card - 2, regions)
        fixed, start, remaining, bound = max(regions, key=lambda row: row[3])
        trillionths = bound.numerator * 10**12 // bound.denominator + 1
        assert trillionths < 2 * 10**12
        print(
            card,
            len(regions),
            trillionths,
            "/10^12",
            fixed,
            start,
            remaining,
            flush=True,
        )


if __name__ == "__main__":
    main()
