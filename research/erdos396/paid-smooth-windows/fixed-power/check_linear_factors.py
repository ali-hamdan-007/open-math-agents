"""Exact checks of the digit criteria at the linear cyclotomic factors."""

from math import isqrt


def valuation(value, prime):
    total = 0
    while value % prime == 0:
        total += 1
        value //= prime
    return total


def factorial_valuation(value, prime):
    total = 0
    while value:
        value //= prime
        total += value
    return total


def carry_levels(value, prime):
    levels = []
    carry = 0
    level = 0
    while value:
        level += 1
        value, digit = divmod(value, prime)
        carry = (2 * digit + carry) // prime
        if carry:
            levels.append(level)
    return levels


def check(side, h, j, d, prime, exponent, cofactor):
    assert prime >= 2 and all(prime % q for q in range(2, isqrt(prime) + 1))
    power = prime ** exponent
    if side == "predecessor":
        B = cofactor * power + 1
        assert prime > 2 * j * (1 + cofactor) ** d
    else:
        B = cofactor * power - 1
        assert d % 2 == 0 and prime > max(2 * h, 2 * j * d * cofactor)
    n = j * B ** d - 1
    demand = sum(valuation(n - i, prime) for i in range(h))
    supply = factorial_valuation(2 * n, prime) - 2 * factorial_valuation(n, prime)
    levels = carry_levels(n, prime)
    assert supply == len(levels)
    if side == "predecessor":
        assert supply == 0 and demand >= exponent
    else:
        assert demand == exponent and supply >= exponent
        assert all(level in levels for level in range(exponent + 1, 2 * exponent + 1))
    print(f"{side}: h={h} j={j} d={d} B={B} p={prime} a={exponent} c={cofactor} "
          f"demand={demand} supply={supply} carries={levels}")


if __name__ == "__main__":
    check("predecessor", 3, 2, 4, 67, 1, 1)
    check("predecessor", 3, 2, 4, 331, 2, 2)
    check("successor", 3, 2, 4, 37, 1, 1)
    check("successor", 3, 2, 4, 17, 2, 1)
    check("successor", 3, 2, 4, 53, 3, 3)
