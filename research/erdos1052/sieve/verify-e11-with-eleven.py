"""Exact chain and 3-adic budget certificates with 3^11 || n and 11 | n."""

from fractions import Fraction as Q
from functools import cache
from math import isqrt, prod


SATURATED = (7, 17, 67, 83, 331, 661)
FIXED = (5, 7, 11, 17, 67, 83, 331, 661)
CHAIN_CUTOFF = 10_000
DENOMINATOR_CUTOFF = 1 << 18


@cache
def prime(n):
    return n == 2 or (n > 2 and n % 2 != 0 and
                       all(n % d for d in range(3, isqrt(n) + 1, 2)))


def valuation(x, p):
    count = 0
    while x % p == 0:
        x //= p
        count += 1
    return count


def unrestricted_chain(q):
    return Q(q + 1, q - 1)


def bound(remaining, absent=(), stop_five=False, nineteen_seed=False):
    excluded = set(SATURATED).union(absent)
    if nineteen_seed:
        # The 5 chain is exactly 5,19. The seed supplies 19.
        assert stop_five
        excluded.update((5, 19))

    @cache
    def chain(q, capacity):
        """Budget counts the 3-costs of all vertices strictly above q."""
        if q > CHAIN_CUTOFF:
            return unrestricted_chain(q)
        step = 2*q
        # First candidate above the cutoff, before applying primality.
        top = step * ((CHAIN_CUTOFF + 1)//step + 1) - 1
        while not prime(top):
            top += step
        # An unknown parent beyond the cutoff, or no parent.
        best_tail = unrestricted_chain(top)
        for parent in range(step - 1, CHAIN_CUTOFF + 1, step):
            if parent in excluded or not prime(parent):
                continue
            if any((parent + 1) % r == 0 for r in excluded):
                continue
            cost = valuation(parent + 1, 3)
            if cost <= capacity:
                best_tail = max(best_tail, chain(parent, capacity - cost))
        return Q(q + 1, q) * best_tail

    # The 3-costs of 5 and 11 were already deducted in 'remaining'.
    table = [Q(1)] * (remaining + 1)
    for q in (5, 11):
        old = table
        table = [max(old[b-j] * (Q(6, 5) if q == 5 and stop_five else chain(q, j))
                     for j in range(b+1)) for b in range(remaining+1)]

    tail = Q(1)
    for j in range(remaining + 1):
        denominator = 2*3**j
        while denominator < DENOMINATOR_CUTOFF:
            root = denominator - 1
            if root >= 5 and root not in FIXED and root not in absent and prime(root):
                old = table
                table = old.copy()
                for b in range(j, remaining + 1):
                    table[b] = max(old[b], *(old[b-j-u] * chain(root, u)
                                             for u in range(b-j+1)))
            denominator *= 2
        # All higher denominators at this j, including composites.
        tail *= Q(denominator, denominator - 4)

    core = (1 + Q(1, 2**15)) * (1 + Q(1, 3**11))
    core *= prod(Q(p+1, p) for p in SATURATED)
    if nineteen_seed:
        core *= Q(20, 19)
    return core * tail * table[-1]


if __name__ == "__main__":
    assert 3**11 + 1 == 4 * 67 * 661
    assert {p for p in SATURATED if any((q+1) % p == 0 for q in FIXED)} == {7,17,83,331}
    assert sum(valuation(q+1, 3) for q in FIXED) == 5
    assert sum(valuation(q+1, 2) for q in FIXED) + valuation(3**11+1, 2) == 16
    cases = [
        ("a = 2 mod 4", 6, (), True),
        ("19,23 absent", 6, (19,23), False),
        ("19,31 absent", 6, (19,31), False),
        ("23,31 absent", 6, (23,31), False),
        ("3 | a, a odd, 19 absent", 4, (19,), False),
    ]
    for label, remaining, absent, stop in cases:
        value = bound(remaining, absent, stop)
        assert value < 2, label
        ceiling = -(-value.numerator * 10**12 // value.denominator)
        print(f"{label}: {ceiling}/10^12")
    assert 2**9 + 1 == 3**3 * 19
    for missing in (23, 31, 43, 47, 61, 127):
        value = bound(3, (missing,), True, True)
        assert value < 2
        ceiling = -(-value.numerator * 10**12 // value.denominator)
        print(f"a = 9 mod 18, {missing} absent: {ceiling}/10^12")
