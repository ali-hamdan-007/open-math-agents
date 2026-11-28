"""Exact arithmetic certificate for the H3 simple-prime chain bounds."""

from fractions import Fraction
from functools import cache
from itertools import islice
from math import factorial, isqrt, prod

F = Fraction
CHAIN_PER_DENOMINATOR = F(25 * 14, 12 * 13)
DENOMINATOR_CUTOFF = 100_000


@cache
def is_prime(n):
    if n < 2 or n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def primes_from(start):
    n = start
    while True:
        if is_prime(n):
            yield n
        n += 1


@cache
def least_possible_simple_parent(q):
    for multiplier in range(2, 146, 6):
        candidate = multiplier * q - 1
        if is_prime(candidate):
            return candidate
    return 146 * q - 1


def smooth_denominators(primes):
    values = [1]
    for prime in primes:
        extended = []
        for value in values:
            while value <= DENOMINATOR_CUTOFF:
                extended.append(value)
                value *= prime
        values = extended
    return values


@cache
def fixed_prime_weight(fixed):
    primes = (5, *fixed)
    all_mass = prod(F(p, p - 1) for p in primes)
    signed_mass = prod(F(p, p - (1 if p % 3 == 1 else -1)) for p in primes)
    parity_mass = (all_mass + signed_mass / 3) / 2
    weight = CHAIN_PER_DENOMINATOR * parity_mass
    for denominator in smooth_denominators((2, *primes)):
        if denominator % 2 or denominator % 3 != 2:
            continue
        q = denominator - 1
        general = CHAIN_PER_DENOMINATOR / denominator
        if q < 13 or q in primes or not is_prime(q):
            weight -= general
        else:
            parent = least_possible_simple_parent(q)
            refined = F(1, q) + F(2, parent - 1)
            weight -= max(F(0), general - refined)
    return weight, all_mass


def exp_upper(weight):
    return sum(weight**j / factorial(j) for j in range(5)) + (
        weight**5 / factorial(5) / (1 - weight / 6)
    )


def bounds(fixed, start, remaining):
    weight, all_mass = fixed_prime_weight(fixed)
    least = tuple(islice(primes_from(start), remaining))
    tail_mass = all_mass * (
        F(257, 256) * prod(F(p, p - 1) for p in least) - 1
    )
    weight += CHAIN_PER_DENOMINATOR * tail_mass
    core = (1 + F(1, 2**16)) * (1 + F(1, 25)) * (1 + F(1, 257**2))
    core *= prod(1 + F(1, p * p) for p in (*fixed, *least))
    return weight, core


def certify(fixed, start, remaining, terminal_regions):
    for candidate in primes_from(start):
        weight, core = bounds(fixed, candidate, remaining)
        if 0 <= weight < 1:
            total = exp_upper(weight) * core
            if total < 2:
                terminal_regions.append((fixed, candidate, remaining, total))
                return
        assert remaining > 0, (fixed, candidate, weight, core)
        assert candidate <= 3000, (fixed, candidate, remaining)
        certify((*fixed, candidate), candidate + 1, remaining - 1, terminal_regions)


def main():
    for card in range(2, 11):
        regions = []
        certify((), 7, card - 2, regions)
        largest = max(result for _, _, _, result in regions)
        millionths = largest.numerator * 1_000_000 // largest.denominator + 1
        assert millionths < 2_000_000
        print(
            f"|S|={card}: {len(regions)} terminal regions; "
            f"abundance < {millionths}/1000000 < 2"
        )


if __name__ == "__main__":
    main()
