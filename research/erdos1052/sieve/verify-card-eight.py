#!/usr/bin/env python3
"""One-sided exact-rational sieve for the |S| <= 8 Erdős 1052 H3 paper bound.

This is a research certificate, not a Lean proof.  A failed Miller--Rabin
screen certifies compositeness.  An accidental pseudoprime pass only enlarges
the upper bound, so it cannot invalidate the final strict inequalities.
For the enumerated z <= 10^6 the selected bases are deterministic as well.
"""

from fractions import Fraction as F
from functools import lru_cache

Y = lambda q: F(q + 1, q)
B = lambda q: F(q + 1, q - 1)


@lru_cache(maxsize=200000)
def prime_screen(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, t = n - 1, 0
    while d % 2 == 0:
        d //= 2
        t += 1
    for p in (2, 3, 5, 7, 11, 13, 17):
        x = pow(p, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(t - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


@lru_cache(maxsize=60000)
def chain_weight(q: int, depth: int) -> F:
    if not depth:
        return B(q)
    if prime_screen(2 * q - 1):
        return Y(q) * chain_weight(2 * q - 1, depth - 1)
    multiplier = next(
        (m for m in (8, 32, 38) if prime_screen(m * q - 1)), 128
    )
    return Y(q) * B(multiplier * q - 1)


def fiber_excess(z: int) -> F:
    value = F(4, 3 * (2048 * z - 2))
    for j in range(1, 12):
        q = 2**j * z - 1
        if q % 3 == 1 and prime_screen(q):
            value += chain_weight(q, 5) - 1
    return value - F(113, 100 * z)


hits = 0
for z in range(6302, 1000001):
    if prime_screen(z):
        hits += 1
        cap = F(1392 if z == 6841 else 127, 10**9)
        assert fiber_excess(z) < cap
assert hits == 77678

mersenne = (
    Y(8191)
    * Y(16381)
    * B(622477)
    * Y(131071)
    * B(4194271)
    * Y(524287)
    * B(1048573)
    * F(2**29, 2**29 - 1)
)

target = F(33572107, 33554432)
for s in (9, 10):
    c = (s + 3) * 2097 // 4 + s + 2
    e = F(4, 2097 * (s + 3))
    terminal = (
        F(113, 100) * e
        + F(1392 + (s - 1) * 204, 10**9)
        + F(1334, 1000) * e**2 / (1 - e)
    )
    with_7927 = (
        B(38 * min(7927, c) - 1)
        * Y(7927)
        * B(2000000)
        * B(228223)
    )
    without_7927 = B(37657) ** 2 * B(228223)
    correction = (1 + F(1, 2**128)) * (1 + F(1, 2097 * 2100))
    upper = correction * mersenne * max(with_7927, without_7927) / (1 - terminal)
    assert upper < target
    print(s, upper, float(upper), "margin", float(target - upper))
