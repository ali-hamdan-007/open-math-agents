"""Exact finite checks of the parameter construction and the local lift map."""

from collections import Counter
from math import gcd, isqrt, prod


def primes(limit):
    result = []
    for candidate in range(2, limit + 1):
        if all(candidate % p for p in result if p <= isqrt(candidate)):
            result.append(candidate)
    return result


def valuation(n, p):
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def factorial_valuation(n, p):
    v = 0
    while n:
        n //= p
        v += n
    return v


def carries(n, p):
    total = carry = 0
    while n:
        n, digit = divmod(n, p)
        carry = (2 * digit + carry) // p
        total += carry
    return total


def polynomial(degrees):
    h = len(degrees)
    D = prod(degrees)
    U = (2 * h * D) ** 2
    Q = prod(primes(U))
    coefficient = Q ** D
    for p in primes(h):
        power = p
        logarithm = 0
        while power <= h:
            logarithm += 1
            power *= p
        e = 1 + max(logarithm, factorial_valuation(h, p))
        while any((e - valuation(j, p)) % degree
                  for j, degree in enumerate(degrees, start=1)):
            e += 1
        coefficient *= p ** e
    return coefficient, D, U


def check_lifts(degrees, p, r):
    coefficient, D, U = polynomial(degrees)
    assert p > U
    modulus = p ** r
    for j in range(1, len(degrees) + 1):
        roots = [t for t in range(p) if coefficient * pow(t, D, p) % p == j]
        assert len(roots) <= gcd(D, p - 1)
        expected = set(range(j - 1, modulus, p))
        for root in roots:
            actual = {(coefficient * pow(t, D, modulus) - 1) % modulus
                      for t in range(root, modulus, p)}
            assert actual == expected
        print(f"degrees={degrees} p={p} r={r} offset={j - 1} "
              f"roots={len(roots)} lifts per root={len(expected)}")


def check_interval(degrees, T):
    coefficient, D, U = polynomial(degrees)
    cutoff = isqrt(T)
    tested_primes = primes(max(U, cutoff))
    failures = Counter()
    successful = 0
    for t in range(T, 2 * T):
        n = coefficient * t ** D - 1
        unpaid = []
        for p in tested_primes:
            demand = sum(valuation(n - i, p) for i in range(len(degrees)))
            supply = factorial_valuation(2 * n, p) - 2 * factorial_valuation(n, p)
            assert supply == carries(n, p)
            if demand > supply:
                assert p > U
                unpaid.append(p)
        failures.update(unpaid)
        successful += not unpaid
    print(f"degrees={degrees} T={T} U={U} cutoff={cutoff} "
          f"successful={successful}/{T} unpaid-by-prime={dict(sorted(failures.items()))}")


if __name__ == "__main__":
    check_lifts((1, 2), 67, 3)
    check_lifts((3,), 37, 3)
    check_interval((1,), 2048)
    check_interval((1, 2), 8192)
