#!/usr/bin/env python3
"""Exact rank-two odd-part sieves, using Python's standard library only."""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import isqrt, prod

PRIME_BOUND = 10**6
MAX_T = 26
CONTINUATION_SEED_BOUND = 4000
CORE = (5, 7, 11, 13, 17, 19)
REGISTERED = {
    1: (5,9,11,13,17,19,37,41,43,47,49,53,61,67,71,73,79,83,89,97,101,
        107,109,113,127,131,139,149,151,157,163,167,173,179,181,191,193,197,199),
    2: (5,9,13,17,19,23,29,37,41,43,47,49,53,59,71,73,79,89,97,101,103,107,
        109,113,121,127,137,149,157,163,167,173,179,181,193,197),
}
BRANCHES = (1, 2, *range(18, MAX_T+1))
ANCHORS = {
    19: (7340033, 6616514561),
    23: (167772161,),
    24: (2483027969,),
    32: (6098853560321,),
    36: (2748779069441,),
    40: (4186940278571009,),
}


def primes_up_to(bound):
    flags = bytearray(b"\1") * (bound + 1)
    flags[:2] = b"\0\0"
    for p in range(2, isqrt(bound) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((bound-p*p)//p + 1)
    return [n for n in range(2, bound + 1) if flags[n]]


def factor(n, primes):
    powers = {}
    for p in primes:
        if p*p > n:
            break
        while n % p == 0:
            powers[p] = powers.get(p, 0) + 1
            n //= p
    if n > 1:
        powers[n] = 1
    return powers


def prime(q, primes):
    for p in primes:
        if p*p > q:
            return True
        if q % p == 0:
            return q == p
    assert primes[-1] > isqrt(q)
    return True


def witness_sets(primes):
    rows = defaultdict(dict)
    def capture(q):
        order = q-1
        for p in factor(order, primes):
            while order % p == 0 and pow(5, order//p, q) == 1:
                order //= p
        two_part = order & -order
        if two_part < 4:
            return
        t = two_part.bit_length() - 2
        d = order // two_part
        assert pow(5, (1 << t)*d, q) == q-1
        odd_seed_valuation = pow(5, (1 << t)*d, q*q) != q*q-1
        rows[t][q] = (d, odd_seed_valuation)
    for q in primes:
        if q > PRIME_BOUND:
            break
        if q % 12 == 5 and q > 5:
            capture(q)
    for t in range(1, MAX_T+1):
        for k in range(1, CONTINUATION_SEED_BOUND, 2):
            q = (1 << (t+1))*k + 1
            if q > PRIME_BOUND and q % 3 == 2 and q % 5 in (2,3) and prime(q, primes):
                capture(q)
    for t, anchors in ANCHORS.items():
        for q in anchors:
            # Every prime r | q has order of 5 equal to 2^(t+1).
            # Thus r > 2^(t+1) > sqrt(q), which proves q prime.
            assert q % 6 == 5 and 1 < q < (1 << (t+1))**2
            assert pow(5, 1 << t, q) == q-1
            assert pow(5, 1 << t, q*q) != q*q-1
            rows[t][q] = (1, True)
    return rows


def periodic_fraction(rows, primes, count_parity, prior=()):
    """Return density and number of retained seeds and witness primes."""
    groups = defaultdict(list)
    caps = dict.fromkeys(CORE, 0)
    # Cost 2 certifies immediate exclusion, cost 1 consumes the lone slot.
    costs = {}
    for d, has_odd_valuation in rows.values():
        cost = 2 if count_parity and has_odd_valuation else 1
        costs[d] = min(2, costs.get(d, 0)+cost)
    costs.update(dict.fromkeys(prior, 2))
    if costs.get(1) == 2:
        return Fraction(0), 1, sum(d == 1 for d, _ in rows.values())
    for d, cost in costs.items():
        factors = factor(d, primes)
        external = [(p, exponent) for p, exponent in factors.items() if p not in caps]
        if len(external) > 1:
            continue
        required = tuple(factors.get(p, 0) for p in CORE)
        for p, exponent in zip(CORE, required):
            caps[p] = max(caps[p], exponent)
        p, exponent = external[0] if external else (1, 0)
        groups[p].append((exponent, required, cost))
    external_caps = {p: max(exponent for exponent, _, _ in entries)
                     for p, entries in groups.items()}

    def residue_counts(p, cap):
        return [(p-1)*p**(cap-v-1) for v in range(cap)] + [1]

    weights = {p: residue_counts(p, cap) for p, cap in caps.items()}
    numerator = 0
    for values in product(*(range(caps[p]+1) for p in CORE)):
        zero, one = 1, 0
        for p, entries in groups.items():
            thresholds = sorted(exponent for exponent, required, cost in entries
                                if all(v >= need for v, need in zip(values, required))
                                for _ in range(cost))
            cap = external_caps[p]
            modulus = p**cap
            n_at_least_one = p**(cap-thresholds[0]) if thresholds else 0
            n_at_least_two = p**(cap-thresholds[1]) if len(thresholds) > 1 else 0
            n0 = modulus - n_at_least_one
            n1 = n_at_least_one - n_at_least_two
            zero, one = zero*n0, one*n0 + zero*n1
            if zero == one == 0:
                break
        numerator += (zero+one)*prod(weights[p][v] for p, v in zip(CORE, values))
    modulus = prod(p**cap for p, cap in (caps | external_caps).items())
    retained = sum(len(entries) for entries in groups.values())
    return Fraction(numerator, modulus), retained, len(rows)


def ceiling_decimal(fraction):
    scale = 10**6
    rounded = -(-fraction.numerator * scale // fraction.denominator)
    return f"{rounded//scale}.{rounded%scale:06d}"


def self_check(primes):
    # w(d=1)=1 plus one further prime witness, w(d=5)=1.
    assert periodic_fraction({17:(1, False), 41:(5, False)}, primes, False)[0] == Fraction(4, 5)
    # Two independent witnesses, with an overlap on 5*23.
    rows = {17:(5, True), 41:(23, False)}
    assert periodic_fraction(rows, primes, False)[0] == Fraction(114, 115)
    assert periodic_fraction(rows, primes, True)[0] == Fraction(4, 5)
    # The first witness requires p|u and the second requires p^2|u.
    rows = {17:(23, False), 41:(529, False)}
    assert periodic_fraction(rows, primes, False)[0] == Fraction(528, 529)


if __name__ == "__main__":
    bound = max(isqrt((1 << (MAX_T+1))*CONTINUATION_SEED_BOUND+1)+1, PRIME_BOUND)
    primes = primes_up_to(bound)
    self_check(primes)
    table = witness_sets(primes)
    print("t  count-only  with-parity  prior-only  both       retained  witnesses  seed-1 witnesses")
    woven = [Fraction(0)] * 4
    high = [Fraction(0)] * 2
    for t in BRANCHES:
        rows = table[t]
        direct, retained, _ = periodic_fraction(rows, primes, False)
        parity, _, _ = periodic_fraction(rows, primes, True)
        prior = REGISTERED.get(t, ())
        previous, _, _ = periodic_fraction({}, primes, False, prior)
        combined, _, _ = periodic_fraction(rows, primes, True, prior)
        assert combined <= previous
        anchors = [q for q, (d, _) in rows.items() if d == 1]
        assert parity <= direct
        print(f"{t:2} {ceiling_decimal(direct):>11} {ceiling_decimal(parity):>12} {ceiling_decimal(previous):>11} {ceiling_decimal(combined):>10} {retained:>9} {len(rows):>10}  {anchors}", flush=True)
        for j, density in enumerate((direct, parity, previous, combined)):
            woven[j] += density * Fraction(1, 2**t)
            if t >= 18 and j < 2:
                high[j] += density * Fraction(1, 2**(t-17))
    print("Relative to exponents with t>=18, leaving t>26 unrestricted:",
          *[ceiling_decimal(value+Fraction(1, 2**(MAX_T-17))) for value in high])
    print("Additional anchor exclusions above the density table:",
          [(t, qs) for t, qs in ANCHORS.items() if t > MAX_T])
    print("Relative to all even e, using the registered exclusion of t=3..17 and leaving t>26 unrestricted:",
          *[ceiling_decimal(value+Fraction(1, 2**MAX_T)) for value in woven])
