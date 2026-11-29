"""Exact rational exclusion for the unconstrained cost-five support window.

Every vertex belongs to a closed ordinary prime support. Each ordinary
prime divides at most one successor and occurs there to exponent one.
Known vertices are 5, 11, 19, 31. The seven exclusions are inherited.
See PairedSourceBound.md for the full mathematical statement and proof.
"""
from functools import cache
from fractions import Fraction
from math import prod
from collections import Counter
start = {5, 11, 19, 31}
banned = {3, 7, 17, 67, 83, 331, 661}
upper_window = Fraction(6561, 4096)
lower_window = Fraction(6561, 4096) - Fraction(1, 2 ** 105)

@cache
def permitted_prime(n):
    """Composite witnesses reject a candidate. Accepted extras weaken the bound."""
    if n <= 2:
        return n == 2
    for d in range(2, 100):
        if n % d == 0:
            return n == d
    odd_part = n - 1
    e = (odd_part & -odd_part).bit_length() - 1
    odd_part >>= e
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if not a % n:
            continue
        x = pow(a, odd_part, n)
        if x in (1, n - 1):
            continue
        for index in range(1, e):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True

@cache
def graham_bound(n):
    return Fraction(n + 1, n - 1)

def abundance_factor(n):
    return Fraction(n + 1, n)

def subset_products(holes, cutoff):
    """Return every permitted squarefree product and its vertex bitmask."""
    options = [(1, 0)]
    for position, q in enumerate(holes):
        options.extend([(product * q, mask | 1 << position) for product, mask in options if 2 * product * q <= cutoff + 1])
    return options
counts = Counter()

def search(known, remaining_budget, ratio, lower):
    counts['node'] += 1
    if ratio > upper_window:
        counts['high'] += 1
        return
    assert ratio < upper_window
    f = ratio / (upper_window - ratio)
    minimum = max(lower, -(-f.numerator // f.denominator))
    holes = tuple(sorted((x for x in known if all(((p + 1) % x for p in known)))))
    cutoff = 2 ** 175 if ratio >= lower_window else min(2 ** 175, max(300, int((len(holes) + remaining_budget + 5) * 15 * ratio / (lower_window - ratio))))
    fallback = max(minimum, cutoff + 1)
    rows = []
    for product, mask in subset_products(holes, cutoff):
        for c in range(remaining_budget + 1):
            b = product * 2 * 3 ** c
            m = max(0, (minimum // b).bit_length() - 1)
            x = b << m
            while x - 1 < minimum:
                x *= 2
            while x - 1 <= cutoff:
                n = x - 1
                if n not in known and n not in banned and permitted_prime(n):
                    rows.append((n, c, mask))
                x *= 2
    rows.sort()
    first_dyadic_denominator = 1 << fallback.bit_length()
    mersenne_product = Fraction(first_dyadic_denominator, first_dyadic_denominator - 4)
    least_for_hole = [fallback] * len(holes)
    least_ternary_terminal = fallback
    for candidate, ternary_cost, child_mask in rows:
        if child_mask:
            position = (child_mask & -child_mask).bit_length() - 1
            least_for_hole[position] = min(least_for_hole[position], candidate)
        elif ternary_cost:
            least_ternary_terminal = min(least_ternary_terminal, candidate)
        else:
            mersenne_product *= graham_bound(candidate)
    upper_bound = ratio * mersenne_product * graham_bound(least_ternary_terminal) ** remaining_budget
    upper_bound *= prod(map(graham_bound, least_for_hole), start=Fraction(1))
    if upper_bound < lower_window:
        counts['low'] += 1
        return
    if not rows:
        raise ValueError(('unclosed', known, minimum, remaining_budget))
    p, c, _ = rows[0]
    search(known | {p}, remaining_budget - c, ratio * abundance_factor(p), p + 1)
    search(known, remaining_budget, ratio, p + 1)

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    search(start, 3, prod(map(abundance_factor, start), start=Fraction(1)), 5)
    print(counts)
    assert counts == Counter(node=2036753, low=1018377)
