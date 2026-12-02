from fractions import Fraction
from math import isqrt


def odd_primes():
    primes = []
    candidate = 3
    while True:
        limit = isqrt(candidate)
        is_prime = True
        for prime in primes:
            if prime > limit:
                break
            if candidate % prime == 0:
                is_prime = False
                break
        if is_prime:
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
assert Fraction(1, 2) + second_mass < Fraction(51, 20)
print("Verified: at least 1412 primes on B and p > 10**5038.")
