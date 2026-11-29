"""Find rank-two obstruction witnesses by an exact bounded search on a multiplier."""
from math import gcd, prod

small_primes = (5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
sieve = prod(small_primes)


def witnesses(level):
    power = 1 << level
    for multiplier in range(1, 385):
        q = 2 * power * multiplier + 1
        if q % 3 != 2 or gcd(q, sieve) != 1:
            continue
        if pow(5, power, q) != q - 1:
            continue
        # Every prime divisor has ord(5) = 2*power. Two would exceed q.
        assert q < (2 * power) ** 2
        if pow(5, power, q*q) != q*q - 1:
            yield multiplier, q


if __name__ == '__main__':
    for t in range(41, 257):
        for k, q in witnesses(t):
            print(t, k, q, flush=True)
