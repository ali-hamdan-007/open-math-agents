"""Exact simple-chain upper bounds for the 223 and 607 family."""
from fractions import Fraction as Q
from functools import cache
from math import isqrt, prod

SMALL = (3, 5, 7, 19, 31, 223, 607)
OCCUPIED = (3, 5, 7, 19)
LIMIT = 4_000_000
PRIME_LIMIT = 250_100
CORE = prod(Q(p + 1, p) for p in SMALL)
GAP = 1 - CORE / 2
MIN_REPEATED = 2626


def primes_through(limit):
    prime = bytearray(b'\1') * (limit + 1)
    prime[:2] = b'\0\0'
    for factor in range(2, isqrt(limit) + 1):
        if prime[factor]:
            erase(prime, factor * factor, factor)
    return prime


def erase(table, first, step):
    if first < len(table):
        table[first::step] = b'\0' * ((len(table) - 1 - first) // step + 1)


def erase_successors(table, divisor):
    step = 2 * divisor
    first = step * ((2100 + step) // step) - 1
    erase(table, first, step)


def possible_simple(prime):
    allowed = bytearray(len(prime))
    for p in SMALL:
        allowed[p] = 1
    allowed[2101::6] = prime[2101::6]
    for p in OCCUPIED:
        erase_successors(allowed, p)
    for p in range(3, MIN_REPEATED, 2):
        if prime[p]:
            if not allowed[p]:
                erase_successors(allowed, p)
            erase_successors(allowed, p * p)
    return allowed


def make_weights(allowed):
    limit = len(allowed)-1

    @cache
    def tail(q):
        assert q % 6 == 1
        first = 2 * q - 1
        step = 6 * q
        next_outside = first + step * max(0, (limit - first) // step + 1)
        bound = Q(2, next_outside - 1)
        for parent in range(first, limit + 1, step):
            if allowed[parent]:
                if Q(2, parent - 1) <= bound:
                    break
                bound = max(bound, Q(1, parent) + tail(parent))
        return bound

    def singleton(z):
        d = (2 if z % 3 == 1 else 4) * z
        bound = Q(0)
        while d - 1 <= limit:
            if allowed[d - 1]:
                bound += Q(1, d - 1) + tail(d - 1)
            d *= 4
        return bound + Q(8, 3 * (d - 2))

    return tail, singleton


def kernel_terms(cardinality):
    cap = Q(4, 2097 * (cardinality + 3))
    minimum = (1 / cap + cardinality + 2).__ceil__()
    k = Q(minimum, minimum - 1)
    coefficient = Q(4, 3) * k
    higher_powers = coefficient * (k / (1 - k * cap) - 1) * cap
    repeated = cap / minimum
    return cap, minimum, coefficient, higher_powers + repeated


