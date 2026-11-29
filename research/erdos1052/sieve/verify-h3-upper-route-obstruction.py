"""Fixed finite data for the unbounded H3 seed-and-repeated-balance model."""

from math import isqrt, lcm, prod


def prime(n):
    if n <= 2:
        return n == 2
    return n % 2 == 1 and all(n % d for d in range(3, isqrt(n) + 1, 2))


def odd_factors(n):
    while n % 2 == 0:
        n //= 2
    d = 3
    while d*d <= n:
        if n % d == 0:
            yield d
            while n % d == 0:
                n //= d
        d += 2
    if n > 1:
        yield n


if __name__ == "__main__":
    core = [q for q in range(13, 60794, 6) if prime(q) and (q + 1) % 257]
    cost = sum(((q + 1) & -(q + 1)).bit_length() - 1 for q in core)
    numerator = prod(q + 1 for q in core)
    denominator = prod(core)
    lower = numerator * 10**12 // denominator
    upper = -(-numerator * 10**12 // denominator)
    fixed = {r for q in core for r in odd_factors(q + 1)} - set(core)
    period = lcm(514, *(q - 1 for q in core))
    assert (len(core), cost, len(fixed), max(fixed)) == (3035, 6074, 424, 17989)
    assert 5 in fixed and 3 not in fixed and 257 not in fixed
    assert lower == 2_000_021_202_874 and upper == lower + 1
    assert lower * denominator < numerator * 10**12 < upper * denominator
    assert all(period % (q - 1) == 0 and 257 % q for q in core)
    assert period % 514 == 0
    for k in (1, 2, 3):
        a = 8 * (1 + period*k)
        assert a % 16 == 8 and (pow(2, a % (256*257), 257**2) + 1) % 257**2 == 257
        assert all(pow(2, a % (q - 1), q) == 256 % q for q in core)
        s_max = len(fixed) + a//5 + a//8
        assert a + 1 - 2*s_max - cost >= 0
        assert a + 1 - s_max >= 2457
        assert (1 + 2*s_max + len(core) + a + 1 - 2*s_max - cost) % 2 == 1
    print(f"core primes {len(core)}, dyadic cost {cost}")
    print(f"other odd successor primes {len(fixed)}, maximum {max(fixed)}")
    print(f"{lower}/10^12 < core abundance < {upper}/10^12")
    print("period bits", period.bit_length())

