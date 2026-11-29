"""Reproduce and audit the finite prime set used in the fixed-cardinality construction."""
from collections import Counter
from math import isqrt

LIMIT = 15_000_000
SCALE = 2**60


def prime_sieve(limit):
    flags = bytearray([1]) * (limit + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((limit - p*p) // p + 1)
    return flags


def select(prime):
    unavailable = bytearray(LIMIT + 1)
    selected = []
    floor_register = SCALE
    two_cost = 0
    for p in range(13, LIMIT + 1, 6):
        if not prime[p] or unavailable[p]:
            continue
        selected.append(p)
        floor_register = floor_register * (p + 1) // p
        two_cost += ((p + 1) & -(p + 1)).bit_length() - 1
        if floor_register > 2*SCALE and (two_cost - len(selected)) % 2 == 1:
            return selected, floor_register
        reserved = False
        for q in range(2*p - 1, LIMIT + 1, 6*p):
            if prime[q] and not unavailable[q]:
                if (q + 1) % (p*p) == 0 or reserved:
                    unavailable[q] = 1
                else:
                    reserved = True
    raise AssertionError("insufficient search range")


def audit():
    prime = prime_sieve(LIMIT)
    selected, register = select(prime)
    core = set(selected)
    assert len(core) == len(selected)
    divisors = [p for p in range(2, isqrt(max(core) + 1) + 1) if prime[p]]
    valuations = Counter()
    for p in core:
        assert prime[p] and p % 6 == 1
        remainder = p + 1
        for q in divisors:
            if q*q > remainder:
                break
            while remainder % q == 0:
                remainder //= q
                valuations[q] += 1
        if remainder > 1:
            assert prime[remainder]
            valuations[remainder] += 1
    external = set(valuations) - core - {2}
    assert all(valuations[q] <= 1 for q in core)
    assert 5 in external and 3 not in external
    assert 2*SCALE < register and 100*register < 201*(SCALE - len(core))
    assert (len(core), max(core), valuations[2], register) == (
        196651, 11275609, 384682, 2305843110707114378)
    print("simple core size", len(core))
    print("largest simple core prime", max(core))
    print("total dyadic cost", valuations[2])
    print("outside odd primes", len(external))
    print("augmented fixed repeated-support cardinality", len(external) + 1)
    print("unaugmented fixed repeated-support cardinality", 2)
    print("abundance bounds", f"{register}/{SCALE}", f"{register}/{SCALE-len(core)}")


if __name__ == "__main__":
    audit()
