"""Exact integer certificate for closed supports with ternary cost at most four.
Adapted from the fork e11 integer chain-cap verifier. Run with Python 3, no -O.
"""
import argparse
from functools import lru_cache
from math import isqrt
from time import monotonic


R = 243
BAN = {3}
MAXIMUM = 2**175
SMALL_PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)
EXPONENTS = {
    e for e in range(2, 178) if all(e % d for d in range(2, isqrt(e) + 1))
}


def less(a, b):
    return a[0] * b[1] < b[0] * a[1]


@lru_cache(750000)
def possible_prime(n):
    """Each rejection is a divisibility or strong Fermat witness."""
    if any(n % q == 0 and n != q for q in SMALL_PRIMES):
        return False
    odd_part = n - 1
    shifts = (odd_part & -odd_part).bit_length() - 1
    odd_part >>= shifts
    for base in (2, 325, 9375, 28178):
        if base % n == 0:
            continue
        residue = pow(base, odd_part, n)
        if residue in (1, n - 1):
            continue
        for _ in range(shifts - 1):
            residue = residue * residue % n
            if residue == n - 1:
                break
        else:
            return False
    return True


@lru_cache(750000)
def endpoint_cap(n):
    """Bound the endpoint factor and the chain above its first possible parent."""
    for multiplier in range(1, 13):
        parent = 2 * multiplier * n - 1
        if possible_prime(parent):
            break
    else:
        parent = 26 * n - 1
    return (n + 1) * (parent + 1), n * (parent - 1)


def candidates(holes, budget, lower, cutoff, keep_prime=possible_prime,
               filter_pure_exponents=True):
    subsets = [(1, 0)]
    for i, q in enumerate(holes):
        subsets.extend([
            (base * q, mask | (1 << i))
            for base, mask in subsets
            if 2 * base * q <= cutoff + 1
        ])
    for base, mask in subsets:
        for cost in range(budget + 1):
            odd_part = base * 3**cost
            if 2 * odd_part > cutoff + 1:
                break
            exponent = max(1, (lower // odd_part).bit_length() - 1)
            if (odd_part << exponent) <= lower:
                exponent += 1
            stride = 1
            if cost == 0:
                exponent += int((odd_part << exponent) % 3 != 2)
                stride = 2
            successor = odd_part << exponent
            while successor <= cutoff + 1:
                n = successor - 1
                if ((cost or mask or not filter_pure_exponents or exponent in EXPONENTS)
                        and n not in BAN and keep_prime(n)):
                    yield n, cost, mask
                successor <<= stride
                exponent += stride


def verify(width):
    window_denominator = 2**width
    lower_numerator = R * 2**(width-7) - 1
    nodes = leaves = high = 0
    start = monotonic()

    def visit(known, holes, numerator, denominator, budget, lower):
        nonlocal nodes, leaves, high
        nodes += 1
        if nodes % 200000 == 0:
            print(nodes, leaves, high, 'time', round(monotonic() - start, 1), flush=True)

        upper_gap = R * denominator - 128 * numerator
        if upper_gap < 0:
            high += 1
            return
        assert upper_gap
        narrow_gap = lower_numerator * denominator - window_denominator * numerator
        if narrow_gap <= 0:
            raise AssertionError(('unexcluded model', known, holes, numerator, denominator, budget))

        lower = max(lower, -((-128 * numerator) // upper_gap))
        cutoff = min(
            MAXIMUM,
            max(300, 10 * (len(holes) + budget + 4) * window_denominator * numerator // narrow_gap),
        )
        beyond = max(lower, cutoff + 1)
        fallback = (beyond + 1, beyond - 1)
        per_hole = [fallback] * len(holes)
        paid = [fallback] * budget

        # Pure Mersennes above the cutoff have odd exponents, hence their
        # dyadic denominators contribute reciprocals with ratio at most 1/4.
        exponent = beyond.bit_length()
        first_denominator = 2**(exponent + (exponent % 2 == 0))
        upper = 3 * first_denominator
        down = 3 * first_denominator - 8
        first = None

        for n, cost, mask in candidates(holes, budget, lower, cutoff):
            if first is None or n < first[0]:
                first = (n, cost, mask)
            if mask:
                i = (mask & -mask).bit_length() - 1
                if less(per_hole[i], (n + 1, n - 1)):
                    cap = endpoint_cap(n)
                    if less(per_hole[i], cap):
                        per_hole[i] = cap
            elif cost:
                i = 0
                for j in range(1, budget):
                    if less(paid[j], paid[i]):
                        i = j
                if less(paid[i], (n + 1, n - 1)):
                    cap = endpoint_cap(n)
                    if less(paid[i], cap):
                        paid[i] = cap
            else:
                cap_numerator, cap_denominator = endpoint_cap(n)
                upper *= cap_numerator
                down *= cap_denominator

        for cap_numerator, cap_denominator in per_hole + paid:
            upper *= cap_numerator
            down *= cap_denominator
        if window_denominator * numerator * upper < lower_numerator * denominator * down:
            leaves += 1
            return
        if first is None:
            raise AssertionError(('unresolved', known, holes, numerator, denominator, budget, lower, cutoff))

        n, cost, mask = first
        next_holes = tuple(q for i, q in enumerate(holes) if not (mask >> i & 1)) + (n,)
        visit(known + (n,), next_holes, numerator * (n + 1), denominator * n, budget - cost, n + 1)
        visit(known, holes, numerator, denominator, budget, n + 1)

    visit((), (), 1, 1, 4, 5)
    assert nodes == 2 * (leaves + high) - 1

    assert (nodes, leaves, high) == (1966535, 983268, 0)
    print('CLOSED', nodes, leaves, high, 'time', round(monotonic() - start, 2), flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--width", type=int, choices=(79, 80), default=80)
    verify(parser.parse_args().width)
