"""Check the fixed certificates and sample the unbounded H3 near-model."""

from math import gcd, isqrt, prod


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def main():
    odd_exponents = {5: 2, 13: 1, 257: 2, 4111: 1}
    assert all(is_prime(p) for p in (*odd_exponents, 7, 1321))
    sums = {p: 1 + p**e for p, e in odd_exponents.items()}
    assert sums == {5: 2 * 13, 13: 2 * 7, 257: 2 * 5**2 * 1321, 4111: 16 * 257}
    assert prod(sums.values()) == 2**7 * 5**2 * 7 * 13 * 257 * 1321
    assert {p for p, e in odd_exponents.items() if e >= 2} == {5, 257}
    assert all(p % 3 == 1 for p, e in odd_exponents.items() if e == 1)
    assert all(e % 2 == 0 for p, e in odd_exponents.items() if p % 3 == 2)
    assert prod(sums[p] for p in odd_exponents if p != 5) % 25 == 0
    assert sums[257] % 5 == 0 and sums[4111] % 257 == 0
    assert sums[4111] % 257**2 != 0 and 257 % 96 == 65

    assert pow(2, 8, 257**2) + 1 == 257
    assert pow(2, 4112, 257**2) == 1

    odd_periods = {5: 1, 7: 3, 13: 3, 1321: 15, 4111: 2055}
    for p, period in odd_periods.items():
        assert period % 2 == 1 and pow(256, period, p) == 1

    for k in (1, 2, 3, 4, 17, 257):
        a = 8 * (1 + 514 * k)
        fermat = 2**a + 1
        cofactor, remainder = divmod(fermat, 257)
        assert a >= 488 and a % 16 == 8
        assert a % 32 != 16 and a % 64 != 32 and a % 128 != 64
        assert remainder == 0 and gcd(cofactor, 2 * 5 * 7 * 13 * 257 * 1321 * 4111) == 1
        n = 2**a * prod(p**e for p, e in odd_exponents.items())
        sigma = fermat * prod(sums.values())
        assert sigma == 2**7 * 5**2 * 7 * 13 * 257**2 * 1321 * cofactor
        assert 2 * n == 2**(a + 1) * 5**2 * 13 * 257**2 * 4111
        assert sigma != 2 * n

    print("All fixed arithmetic certificates and six sample members verified.")


if __name__ == "__main__":
    main()
