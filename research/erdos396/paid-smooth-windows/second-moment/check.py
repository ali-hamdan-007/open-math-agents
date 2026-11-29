"""Exact finite-interval check, using Python integers and trial division."""
from fractions import Fraction
from math import comb, isqrt, log, prod


def prime_factors(value):
    factors = []
    divisor = 2
    while divisor * divisor <= value:
        if value % divisor == 0:
            factors.append(divisor)
            while value % divisor == 0:
                value //= divisor
        divisor += 1
    if value > 1:
        factors.append(value)
    return factors


def valuation(value, prime):
    count = 0
    while value % prime == 0:
        count += 1
        value //= prime
    return count


def variance(counts):
    total = len(counts)
    mean = Fraction(sum(counts), total)
    second_moment = Fraction(sum(count * count for count in counts), total)
    return mean, second_moment - mean * mean


def prime(value):
    return value >= 2 and all(value % divisor for divisor in range(2, isqrt(value) + 1))


def cutoff_endpoints(X, offset, exponent, modulus, residue):
    """Enumerate by the complementary factor, without factoring any offset."""
    numerator, denominator = exponent
    limit = 1
    while (limit + 1) ** denominator < X ** (denominator - numerator):
        limit += 1
    endpoints = set()
    for cofactor in range(1, limit + 1):
        first = -(-(X // 2 - offset) // cofactor)
        last = (X - 1 - offset) // cofactor
        for candidate in range(first, last + 1):
            endpoint = cofactor * candidate + offset
            if (endpoint % modulus == residue
                    and candidate ** denominator > X ** numerator
                    and prime(candidate)):
                assert endpoint not in endpoints
                endpoints.add(endpoint)
    return endpoints


def check(X, width, modulus, residue):
    cutoffs = ((3, 4), (7, 8))
    counts = ([], [])
    direct_cutoffs = (set(), set())
    for endpoint in range(X // 2, X):
        if endpoint % modulus != residue:
            continue
        central = comb(2 * endpoint, endpoint)
        window = prod(endpoint - offset for offset in range(width))
        for offset, (numerator, denominator) in enumerate(cutoffs):
            factors = prime_factors(endpoint - offset)
            unpaid = [p for p in factors if valuation(window, p) > valuation(central, p)]
            counts[offset].append(len(unpaid))
            exponents = [log(p) / log(X) for p in unpaid]
            gap = sum(1 / t for t in exponents) - len(unpaid) ** 2
            assert gap >= -1e-10
            for t in exponents:
                if t > 1 / 2:
                    deficit = min((t - 1) ** 2, (2 * t - 1) ** 2) / (t * (1 - t))
                    assert gap >= deficit - 1e-10
            high = [p for p in factors if p ** denominator > X ** numerator]
            assert len(high) <= 1 and all(p in unpaid for p in high)
            if high:
                direct_cutoffs[offset].add(endpoint)
    other_cutoffs = tuple(
        cutoff_endpoints(X, offset, exponent, modulus, residue)
        for offset, exponent in enumerate(cutoffs)
    )
    assert other_cutoffs == direct_cutoffs
    joint_count = len(direct_cutoffs[0] & direct_cutoffs[1])
    print(f"X={X}, h={width}, Q={modulus}, b={residue}, endpoints={len(counts[0])}")
    for offset, count in enumerate(counts):
        mean, var = variance(count)
        print(f"  i={offset}: mean={mean}, variance={var}, cutoff count={len(direct_cutoffs[offset])}")
    print(f"  simultaneous high-cutoff count={joint_count}")


if __name__ == "__main__":
    check(1024, 4, 1, 0)
    check(4096, 5, 9, 5)
