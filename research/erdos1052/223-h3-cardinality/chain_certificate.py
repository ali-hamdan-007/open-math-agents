"""Exact arithmetic for the thick 223 family with a >= 48."""
from fractions import Fraction as Q
from functools import cache
from heapq import nlargest
from math import gcd, isqrt, prod

SMALL = (3, 5, 7, 19, 31, 223, 991, 1783)
OCCUPIED = (3, 5, 7, 31, 223)
FERMAT_FACTORS = (59649589127497217, 5704689200685129054721)
LIMIT = 4_000_000
PRIME_LIMIT = 250_100
CORE = prod(Q(p + 1, p) for p in SMALL)
GAP = 1 - CORE / 2
MIN_REPEATED = 3151


def primes_through(limit):
    prime = bytearray(b'\1') * (limit + 1)
    prime[:2] = b'\0\0'
    for factor in range(2, isqrt(limit) + 1):
        if prime[factor]:
            erase(prime, factor * factor, factor)
    return prime


def erase(table, first, step):
    if first < len(table):
        table[first::step] = b'\0' * ((len(table) - 1 - first) // step + 1)


def erase_successors(table, divisor):
    step = 2 * divisor
    first = step * ((1899 + step) // step) - 1
    erase(table, first, step)


def possible_simple(prime):
    allowed = bytearray(len(prime))
    for p in SMALL:
        allowed[p] = 1
    allowed[1903::6] = prime[1903::6]
    for p in OCCUPIED:
        erase_successors(allowed, p)
    for p in range(3, MIN_REPEATED, 2):
        if prime[p]:
            if not allowed[p]:
                erase_successors(allowed, p)
            erase_successors(allowed, p * p)
    return allowed


def make_weights(allowed):
    limit = len(allowed)-1

    @cache
    def tail(q):
        assert q % 6 == 1
        first = 2 * q - 1
        step = 6 * q
        next_outside = first + step * max(0, (limit - first) // step + 1)
        bound = Q(2, next_outside - 1)
        for parent in range(first, limit + 1, step):
            if allowed[parent]:
                if Q(2, parent - 1) <= bound:
                    break
                bound = max(bound, Q(1, parent) + tail(parent))
        return bound

    def singleton(z):
        d = (2 if z % 3 == 1 else 4) * z
        bound = Q(0)
        while d - 1 <= limit:
            if allowed[d - 1]:
                bound += Q(1, d - 1) + tail(d - 1)
            d *= 4
        return bound + Q(8, 3 * (d - 2))

    return tail, singleton


def kernel_terms(cardinality):
    cap = Q(4, 2097 * (cardinality + 3))
    minimum = (1 / cap + cardinality + 2).__ceil__()
    k = Q(minimum, minimum - 1)
    coefficient = Q(4, 3) * k
    higher_powers = coefficient * (k / (1 - k * cap) - 1) * cap
    repeated = cap / minimum
    return cap, minimum, coefficient, higher_powers + repeated


def ceil_scaled(value, scale):
    return (value * scale).__ceil__()


def check_fermat_facts():
    certificates = (
        (18533742247, 6, {2: 1, 3: 3, 181: 1, 1896229: 1}),
        (116503103764643, 2, {2: 1, 7: 1, 449: 1, 18533742247: 1}),
        (FERMAT_FACTORS[0], 3, {2: 9, 116503103764643: 1}),
        (55515497, 3, {2: 3, 6939437: 1}),
        (733803839347, 2, {2: 1, 3: 1, 2203: 1, 55515497: 1}),
        (FERMAT_FACTORS[1], 21, {2: 9, 3: 5, 5: 1, 12497: 1, 733803839347: 1}),
    )
    proven = set()
    for n, root, factors in certificates:
        assert prod(p**k for p, k in factors.items()) == n-1
        assert pow(root, n-1, n) == 1
        for p in factors:
            assert p in proven or (2 <= p < 7_000_000 and all(p % d for d in range(2, isqrt(p)+1)))
            assert gcd(pow(root, (n-1)//p, n)-1, n) == 1
        proven.add(n)
    assert prod(FERMAT_FACTORS) == 2**128+1
    assert (FERMAT_FACTORS[0]+1) % 3 == (FERMAT_FACTORS[1]+1) % 7 == 0



def main():
    check_fermat_facts()
    prime = primes_through(LIMIT)
    allowed = possible_simple(prime)
    tail, singleton = make_weights(allowed)
    for k in range(11, 31):
        q = 2**k - 1
        if k not in (13, 17, 19):
            assert any(q % d == 0 for d in range(2, isqrt(q) + 1))
    fixed = sum(tail(q) for q in (19, 991, 1783))
    fixed += sum(Q(1, q) + tail(q) for q in (8191, 131071, 524287))
    fixed += Q(1, 2**28) + Q(1, 2**48)
    assert fixed < Q(356319, 10**9), fixed
    print('fixed chain and dyadic upper numerator over 10^12:', ceil_scaled(fixed, 10**12))

    cap, minimum, coefficient, residual = kernel_terms(12)
    assert minimum == 7878
    large = fixed + coefficient * cap + residual
    assert large < GAP
    print('all cardinalities at least 12, upper numerator over 10^12:', ceil_scaled(large, 10**12))

    print('7927 simple | cardinality | upper numerator over 10^12')
    for simple_7927 in (False, True):
        scoped = possible_simple(prime)
        if simple_7927:
            erase_successors(scoped, 991)
            scoped[7927] = 1
        else:
            scoped[7927] = 0
        scoped_tail, scoped_singleton = make_weights(scoped)
        scoped_fixed = sum(scoped_tail(q) for q in (19, 991, 1783))
        scoped_fixed += sum(Q(1, q) + scoped_tail(q) for q in (8191, 131071, 524287))
        scoped_fixed += Q(1, 2**28) + Q(1, 2**48)
        scoped_profiles = {p: scoped_singleton(p) for p in range(MIN_REPEATED, PRIME_LIMIT)
                           if prime[p] and (p != 7927 or not simple_7927)}
        rows = ((10, Q(114, 100)), (11, Q(111, 100)))
        if not simple_7927:
            rows = ((9, Q(114, 100)), *rows)
        for s, dual in rows:
            cap, minimum, coefficient, residual = kernel_terms(s)
            high = max(0, coefficient - dual) / PRIME_LIMIT
            penalties = nlargest(s, [max(high, w - dual / p) for p, w in scoped_profiles.items()
                                     if p >= minimum] + [high] * s)
            upper = scoped_fixed + residual + dual * cap + sum(penalties)
            assert upper < GAP
            print(simple_7927, s, ceil_scaled(upper, 10**12))

        if simple_7927:
            cap, minimum, coefficient, residual = kernel_terms(9)
            dual = Q(111, 100)
            larger_limit = 500_000
            high = max(0, coefficient - dual) / larger_limit
            penalties = nlargest(9, [max(high, scoped_singleton(p) - dual / p)
                                     for p in range(minimum, larger_limit)
                                     if prime[p] and p not in (6841, 7927)] + [high] * 9)
            upper = scoped_fixed + residual + dual * cap + sum(penalties)
            assert upper < GAP
            print(True, '9 (6841 outside S)', ceil_scaled(upper, 10**12))

            fine = possible_simple(primes_through(8_000_000))
            erase_successors(fine, 991)
            fine[7927] = 1
            _, refined_singleton = make_weights(fine)
            upper = (scoped_fixed + residual + refined_singleton(6841)
                     + coefficient * (cap - Q(1, 6841)))
            assert upper < GAP
            print(True, '9 (6841 in S)', ceil_scaled(upper, 10**12))

    profiles = {p: singleton(p) for p in range(MIN_REPEATED, PRIME_LIMIT) if prime[p]}
    cap, minimum, coefficient, residual = kernel_terms(3)
    fixed_fermat = coefficient * sum(Q(1, p) for p in FERMAT_FACTORS)
    survivors = [p for p, w in profiles.items() if w + fixed + fixed_fermat + residual >= GAP]
    assert coefficient / PRIME_LIMIT + fixed + fixed_fermat + residual < GAP
    assert survivors == [3181, 3331, 3391, 3709, 3769, 4159, 4231, 4261, 4951]
    print('possible r at cardinality 3:', survivors)


if __name__ == '__main__':
    main()
