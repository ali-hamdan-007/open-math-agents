"""Reproduce the support implications using exact rational bounds."""
from fractions import Fraction
from math import prod
import check_support as support

def ceiling(x):
    return -(-x.numerator // x.denominator)

for limit, extra, exclude, cap in [
    (100000, set(), {607}, 1999825536),
    (300000, {607}, {3967,4111}, 1999919580),
]:
    support.LIMIT = limit
    forced = support.ORIGINAL | extra
    upper, _, _ = support.bound(support.candidates(), forced, exclude)
    value = ceiling(upper * 10**9)
    print(limit, sorted(exclude), value)
    assert value <= cap < 2 * 10**9
forced = support.ORIGINAL | {607,3967,4111}
assert prod(Fraction(p+1,p) for p in forced) > 2
