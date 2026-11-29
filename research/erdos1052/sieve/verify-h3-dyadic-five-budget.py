"""Directed fixed-point certificate for the H3 bound T >= 2457."""

from math import isqrt


SCALE = 1 << 96
CUTOFF = 100_000
M = 45_000
T_MAX = 2_456


def primes_up_to(limit):
    flags = bytearray([1]) * (limit + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            multiples = range(p * p, limit + 1, p)
            flags[p * p :: p] = bytes(len(multiples))
    return [p for p in range(2, limit + 1) if flags[p]]


def multiply_up(register, numerator, denominator):
    """Upper-bound register * numerator / denominator in the same units."""
    return (register * numerator + denominator - 1) // denominator


def ceil12(register):
    return multiply_up(register, 10**12, SCALE)


def baseline(primes):
    value = multiply_up(SCALE, 2**488 + 1, 2**488)
    for p in primes:
        if p >= 5:
            value = multiply_up(value, p*p + 1, p*p)
    return multiply_up(value, CUTOFF + 1, CUTOFF)


def main():
    primes = primes_up_to(CUTOFF)
    base = baseline(primes)
    charged = multiply_up(base, (M + 1)**T_MAX, M**T_MAX)
    low = multiply_up(charged, 201**4, 200**4)
    high = multiply_up(charged, 25 * (5**6 + 1), 26 * 5**6)
    active_low = active_high = 0
    for q in primes:
        if q >= M:
            break
        if q < 13 or q % 6 != 1:
            continue
        successor = q + 1
        cost2 = (successor & -successor).bit_length() - 1
        numerator = q * successor * M**cost2
        denominator = (q*q + 1) * (M + 1)**cost2
        if numerator > denominator:
            high = multiply_up(high, numerator, denominator)
            active_high += 1
        while successor % 5 == 0:
            numerator *= 200
            denominator *= 201
            successor //= 5
        if numerator > denominator:
            low = multiply_up(low, numerator, denominator)
            active_low += 1

    assert max(low, high) < 2 * SCALE
    assert (active_low, active_high) == (1251, 1651)
    assert ceil12(base) == 1_094_278_848_141
    assert ceil12(low) == 1_948_772_721_828
    assert ceil12(high) == 1_999_975_800_593
    print(f"baseline upper {ceil12(base)}/10^12")
    print(f"e5 <= 4: {active_low} active factors, upper {ceil12(low)}/10^12")
    print(f"e5 >= 6: {active_high} active factors, upper {ceil12(high)}/10^12")


if __name__ == "__main__":
    main()

