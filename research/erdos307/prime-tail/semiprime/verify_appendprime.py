from fractions import Fraction
from math import isqrt


def odd_primes():
    candidate = 3
    primes = []
    while True:
        limit = isqrt(candidate)
        for prime in primes:
            if prime > limit:
                break
            if candidate % prime == 0:
                break
        else:
            primes.append(candidate)
            yield candidate
            candidate += 2
            continue
        if prime > limit:
            primes.append(candidate)
            yield candidate
        candidate += 2


def first_budget(target):
    mass = Fraction()
    product = 1
    for count, prime in enumerate(odd_primes(), start=1):
        previous = mass
        mass += Fraction(1, prime)
        product *= prime
        if mass >= target:
            assert previous < target
            return count, prime, product, mass


first_count, first_prime, first_product, _ = first_budget(Fraction(6, 5))
assert (first_count, first_prime) == (17, 61)
second_target = Fraction(2 * (first_product - 2), first_product)
second_count, second_prime, second_product, second_mass = first_budget(second_target)
assert (second_count, second_prime) == (1412, 11789)
assert second_product - 2 > 10**5038
print("Verified: at least 1412 primes on B and p > 10**5038.")
