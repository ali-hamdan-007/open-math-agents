"""Count prime-local endpoints for the Erdős 396 falling-factorial window."""

from fractions import Fraction
from math import comb
from typing import NamedTuple


class CountBounds(NamedTuple):
    zero_excess: int
    lower: int
    upper: int


def factorial_valuation(n: int, p: int) -> int:
    """Return v_p(n!) for prime p."""
    valuation = 0
    while n >= p:
        n //= p
        valuation += n
    return valuation


def base_digits(n: int, p: int) -> list[int]:
    """Return the digits of a nonnegative integer, least significant first."""
    digits = []
    while n:
        n, digit = divmod(n, p)
        digits.append(digit)
    return digits or [0]


def excess_histogram(
    p: int, h: int, b: int, max_excess: int, *, exact_digits: bool = False
) -> list[int]:
    """Count endpoints h <= n < p**b by excess over the prime-local budget.

    Bin j contains the number with
    b - v_p(h!) + v_p(n falling h) - v_p(binomial(2*n,n)) == j.
    The caller supplies an odd prime p, h >= 1, b >= 1 and max_excess >= 0.
    With exact_digits=True, also require n to have exactly b base-p digits.
    """
    if p < 3 or p % 2 == 0 or h < 1 or b < 1 or max_excess < 0:
        raise ValueError("require odd p >= 3, h >= 1, b >= 1 and max_excess >= 0")
    digits = base_digits(h, p)
    if len(digits) > b:
        return [0] * (max_excess + 1)
    digits += [0] * (b - len(digits))

    # State index 2*a+d holds the carry of z+h and the doubling deficit.
    midpoint = p // 2
    states = [[0] * (max_excess + 1) for _ in range(4)]
    states[1][0] = 1
    for position, digit in enumerate(digits):
        next_states = [[0] * (max_excess + 1) for _ in range(4)]
        # Eliminate z's largest digit at the top when n must have b digits.
        limit = p - int(exact_digits and position == b - 1)
        for index, polynomial in enumerate(states):
            carry, deficit = divmod(index, 2)
            add_cut = min(limit, p - digit - carry)
            double_cut = min(limit, midpoint + 1 - deficit)
            multiplicities = (
                min(add_cut, double_cut),
                max(0, add_cut - double_cut),
                max(0, double_cut - add_cut),
                limit - max(add_cut, double_cut),
            )
            for next_index, multiplicity in enumerate(multiplicities):
                if multiplicity == 0:
                    continue
                increment = (next_index >> 1) + (next_index & 1)
                for excess in range(max_excess + 1 - increment):
                    next_states[next_index][excess + increment] += (
                        multiplicity * polynomial[excess]
                    )
        states = next_states
    # A final carry in z+h is equivalent to n<h.
    return [zero + one for zero, one in zip(states[0], states[1])]


def paid_count(p: int, h: int, b: int, *, exact_digits: bool = False) -> int:
    """Count endpoints for which p's entire valuation demand is paid."""
    if p < 3 or p % 2 == 0 or h < 1 or b < 1:
        raise ValueError("require odd p >= 3, h >= 1 and b >= 1")
    budget = b - factorial_valuation(h, p)
    if budget < 0:
        return 0
    return sum(excess_histogram(p, h, b, budget, exact_digits=exact_digits))


def binomial(n: int, k: int) -> int:
    """Return a binomial coefficient, with out-of-range entries set to zero."""
    return comb(n, k) if 0 <= k <= n else 0


def zero_carry_tail_count(p: int, length: int, excess: int) -> int:
    """Count zero-h suffixes from state (0,0) with the given exact excess."""
    if p < 3 or p % 2 == 0 or length < 0 or excess < 0:
        raise ValueError("require odd p >= 3, length >= 0 and excess >= 0")
    if excess > length:
        return 0
    midpoint = p // 2
    q = midpoint + 1
    if excess == 0:
        return q**length
    count = 0
    for runs in range(1, excess + 1):
        compositions = comb(excess - 1, runs - 1)
        for final_deficit in (0, 1):
            placements = binomial(length - excess, runs - final_deficit)
            if placements:
                changes = 2 * runs - final_deficit
                count += compositions * placements * midpoint**changes * q ** (
                    length - changes
                )
    return count


def paid_count_bounds(p: int, h: int, b: int) -> CountBounds:
    """Return zero-excess count and bounds valid with either endpoint cutoff."""
    if p < 3 or p % 2 == 0 or h < 1 or b < 1:
        raise ValueError("require odd p >= 3, h >= 1 and b >= 1")
    digits = base_digits(h, p)
    if len(digits) > b:
        return CountBounds(0, 0, 0)
    midpoint = p // 2
    q = midpoint + 1
    budget = b - factorial_valuation(h, p)
    length = b - len(digits)
    zero_excess = q**length
    for position, digit in enumerate(digits):
        zero_excess *= min(q - int(position == 0), p - digit)
    if budget < 0:
        return CountBounds(zero_excess, 0, 0)

    separated = binomial(length - budget, budget)
    lower = zero_excess * separated * Fraction(midpoint, q) ** (2 * budget)

    symmetric = [Fraction(1)] + [Fraction(0)] * min(budget, len(digits))
    for position, digit in enumerate(digits):
        capacity = min(q - int(position == 0), p - digit)
        weight = Fraction(p - capacity + int(position != 0), capacity)
        for degree in range(min(position + 1, budget), 0, -1):
            symmetric[degree] += weight * symmetric[degree - 1]

    tail_prefix = [1]
    for degree in range(1, min(length, budget) + 1):
        tail_prefix.append(tail_prefix[-1] + comb(length, degree))
    remainder = sum(
        coefficient * tail_prefix[min(length, budget - degree)]
        for degree, coefficient in enumerate(symmetric)
    ) - separated
    upper = lower + zero_excess * remainder
    return CountBounds(zero_excess, int(lower), int(upper))
