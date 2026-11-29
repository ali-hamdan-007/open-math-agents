"""Search and certify inert factors having exact odd order a power of 5."""

from math import gcd, isqrt


def trial_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def check_clean_example():
    x = 5 ** 4
    primes = (241, 632133361)
    assert x ** 4 - x ** 3 + x ** 2 - x + 1 == primes[0] * primes[1]
    assert all(trial_prime(p) and p % 3 == 1 for p in primes)


def witnesses(first=18, last=256, bound=384, max_level=3):
    for t in range(first, last + 1):
        m = 2 ** (t + 1)
        for level in range(1, max_level + 1):
            order = m * 5 ** level
            for k in range(1, bound + 1):
                q = 1 + 2 * order * k
                if q % 3 != 2 or q >= order ** 2:
                    continue
                if pow(5, order // 2, q) != q - 1:
                    continue
                # A prime divisor r of q has full 2-primary order.
                # If it lacks full 5-primary order, it divides 5^(order/10)+1.
                if gcd(pow(5, order // 10, q) + 1, q) != 1:
                    continue
                # Now every prime divisor r exceeds order > sqrt(q).
                residue = pow(5, order // 2, q * q)
                if residue != q * q - 1:
                    yield t, level, k, q, residue


if __name__ == "__main__":
    check_clean_example()
    for row in witnesses():
        print(*row)
