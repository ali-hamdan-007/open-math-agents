"""Check the weighted-chain inequalities for the exponent-eleven branch."""
from fractions import Fraction
from functools import cache
from math import prod

from verify_e11_with_eleven import SATURATED, prime, valuation

MULTIPLIER = Fraction(1009, 1000)
SCALE = 10**9
ROOTS = (5, 11, 23, 47, 53, 71, 107, 191, 31, 127)
CASES = (
    ("modulo four", 1024, 6, (), True),
    ("19 and 23 absent", 1024, 6, (19, 23), False),
    ("19 and 31 absent", 1024, 6, (19, 31), False),
    ("23 and 31 absent", 1024, 6, (23, 31), False),
    ("odd multiple of three, 19 absent", 8192, 4, (19,), False),
)


def unweighted_envelope(q):
    return Fraction(q + 1, q - 1)


def cost(q):
    return 0 if q in (5, 11) else valuation(q + 1, 3)


def weighted_factor(q):
    return Fraction(q + 1, q) / MULTIPLIER ** cost(q)


def verify_case(cutoff, budget, absent, stop_five):
    fixed = frozenset(SATURATED) | (frozenset({5}) if stop_five else frozenset())
    excluded = fixed | frozenset(absent)
    entries = {}

    def admissible(q):
        return q >= 5 and q not in excluded and prime(q) and all(
            (q + 1) % r for r in excluded
        )

    @cache
    def table(q):
        upper = unweighted_envelope(max(cutoff + 1, 2 * q - 1))
        for parent in range(2 * q - 1, cutoff + 1, 2 * q):
            if admissible(parent):
                upper = max(upper, table(parent))
        upper *= weighted_factor(q)
        scaled = upper * SCALE
        entries[q] = (scaled.numerator + scaled.denominator - 1) // scaled.denominator
        return Fraction(entries[q], SCALE)

    def root_bound(q):
        if not admissible(q):
            return 1
        cap = unweighted_envelope(q) / MULTIPLIER ** cost(q)
        return max(1, min(cap, table(q)))

    fixed_factor = (1 + Fraction(1, 2**15)) * (1 + Fraction(1, 3**11)) * prod(
        1 + Fraction(1, q) for q in fixed
    )
    bound = fixed_factor * MULTIPLIER**budget * Fraction(2048, 2047) * prod(
        root_bound(q) for q in ROOTS
    )
    assert bound < 2
    return bound, entries


if __name__ == '__main__':
    for name, *args in CASES:
        bound, entries = verify_case(*args)
        print(f"{name}: {float(bound):.12f} ({len(entries)} finite entries)")
