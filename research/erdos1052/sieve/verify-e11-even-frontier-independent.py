"""Independently replay the three finite upper-bound trees for the even-index proof.

The upstream multi_remainder theorem charges remaining terminal weights to a
distinct unused ordinary factor, to one ternary unit, or to a Mersenne prime.
This checker sieves all primes through 200000 and factors each successor. Its
branch choice is the least admissible missing prime. The infinite Mersenne
tail is bounded using prod(1-x_i) >= 1-sum(x_i).
"""
from bisect import bisect_left
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import isqrt, prod

CUTOFF = 200_000
FORBIDDEN = {3, 7, 17, 67, 83, 331, 661}
BASE = {5, 11, 19, 31}
TARGET = Fraction(6561, 4096)
LOW = TARGET - Fraction(1, 2**50)
HIGH = TARGET + Fraction(1, 2**50)


def candidate_rows():
    least = list(range(CUTOFF + 2))
    for p in range(2, isqrt(CUTOFF + 1) + 1):
        if least[p] == p:
            for n in range(p*p, CUTOFF + 2, p):
                if least[n] == n:
                    least[n] = p
    rows = []
    for p in range(5, CUTOFF + 1):
        if p in FORBIDDEN or least[p] != p:
            continue
        n = p + 1
        while n % 2 == 0:
            n //= 2
        cost = 0
        while n % 3 == 0:
            n //= 3
            cost += 1
        ordinary = set()
        while n > 1:
            q = least[n]
            if q in ordinary:
                break
            ordinary.add(q)
            n //= q
        else:
            if cost <= 4:
                rows.append((p, cost, ordinary))
    return rows


def factor(p):
    return Fraction(p + 1, p)


@lru_cache(None)
def cap(p):
    return Fraction(p + 1, p - 1)


def certify(rows, budget, fixed, absent=(), blocked=()):
    eligible = [row for row in rows if row[0] not in absent]
    prime_values = [row[0] for row in eligible]
    start_cost = sum(c for p, c, _ in eligible if p in fixed)
    counts = Counter()

    def visit(known, remaining, ratio, lower):
        counts['nodes'] += 1
        if ratio > HIGH:
            counts['above'] += 1
            return
        assert ratio < HIGH
        quotient = ratio / (HIGH - ratio)
        lower = max(lower, -(-quotient.numerator // quotient.denominator))
        beyond = max(CUTOFF + 1, lower)
        open_vertices = {q for q in known if q not in blocked
                         and all((p + 1) % q for p in known)}
        first_for_vertex = dict.fromkeys(open_vertices, beyond)
        first_ternary = beyond
        mersenne_product = Fraction(1)
        first_row = None
        for p, cost, children in eligible[bisect_left(prime_values, lower):]:
            if p in known or cost > remaining or not children <= open_vertices:
                continue
            if first_row is None:
                first_row = (p, cost)
            if children:
                q = min(children)
                first_for_vertex[q] = min(first_for_vertex[q], p)
            elif cost:
                first_ternary = min(first_ternary, p)
            else:
                mersenne_product *= cap(p)
        first_power = 1 << beyond.bit_length()
        upper = (ratio * prod(map(cap, first_for_vertex.values()), start=Fraction(1))
                 * cap(first_ternary)**remaining * mersenne_product
                 * Fraction(first_power, first_power - 4))
        if upper < LOW:
            counts['below'] += 1
            return
        if first_row is None:
            raise ValueError(('unresolved leaf', sorted(known), lower))
        p, cost = first_row
        visit(known | {p}, remaining-cost, ratio*factor(p), p+1)
        visit(known, remaining, ratio, p+1)

    visit(fixed, budget-start_cost, prod(map(factor, fixed), start=Fraction(1)), 5)
    return counts


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    rows = candidate_rows()
    cases = [
        ('23 absent at cost four', 4, BASE, {23}, set()),
        ('43 absent after forcing 23 at cost three', 3, BASE | {23}, {43}, set()),
        ('11 and 23 have no supplier at cost four', 4, BASE | {23}, set(), {11, 23}),
    ]
    for title, *inputs in cases:
        print(title, dict(certify(rows, *inputs)))
