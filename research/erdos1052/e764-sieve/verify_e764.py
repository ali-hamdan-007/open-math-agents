#!/usr/bin/env python3
"""Exact arithmetic verifier for the e=764 residue and factor-chain sieve."""

from collections import deque
from functools import cache
from math import gcd, isqrt, prod

from e764_certificates import ADDITIONAL_PATHS, ADDITIONAL_SQUARES, POCKLINGTON

D = (
    10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35,
    37, 38, 39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65,
    67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91, 94, 95, 97, 106,
    112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141,
    142, 143, 146, 147, 149, 152, 155, 157,
)
THREE_SEED = 3**764 + 1
TRIAL_ROOT_BOUND = 20_000_000
COFACTOR_BOUND = 1000


def primes_through(bound):
    sieve = bytearray(b"\x01") * (bound + 1)
    sieve[0:2] = b"\x00\x00"
    for p in range(2, isqrt(bound) + 1):
        if sieve[p]:
            sieve[p*p:bound+1:p] = b"\x00" * (1 + (bound - p*p) // p)
    return tuple(p for p, marked in enumerate(sieve) if marked)


TRIAL_DIVISORS = primes_through(100_000)


@cache
def is_prime(n):
    if n < 2:
        return False
    if n <= 10**10:
        for p in TRIAL_DIVISORS:
            if p * p > n:
                return True
            if n % p == 0:
                return False
        return True
    a, factors = POCKLINGTON[n]
    assert all(e >= 1 and is_prime(p) for p, e in factors)
    assert len(factors) == len({p for p, _ in factors})
    F = prod(p**e for p, e in factors)
    assert F * F > n and (n - 1) % F == 0
    assert pow(a, n-1, n) == 1
    assert all(gcd(pow(a, (n-1)//p, n) - 1, n) == 1 for p, _ in factors)
    return True


def factor_small(n):
    assert 1 <= n <= 10**10
    factors = {}
    for p in TRIAL_DIVISORS:
        if p * p > n:
            break
        while n % p == 0:
            factors[p] = factors.get(p, 0) + 1
            n //= p
    if n > 1:
        factors[n] = 1
    return factors


def valuation(n, p):
    result = 0
    while n % p == 0:
        result += 1
        n //= p
    return result


def is_perfect_power(n):
    for e in primes_through(n.bit_length()):
        lo = 1
        hi = 2 ** ((n.bit_length() + e - 1) // e)
        while hi - lo > 1:
            x = (lo + hi) // 2
            if x**e <= n:
                lo = x
            else:
                hi = x
        if lo**e == n:
            return True
    return False


def certified_path(p, path):
    assert all(is_prime(q) and q > 3 for q in path)
    root = path[0]
    seed = "3-seed" if root == 41 else "2-seed"
    assert (THREE_SEED % root == 0 if seed == "3-seed"
            else pow(2, 4*p, root) == root - 1)
    assert all((q + 1) % r == 0 for q, r in zip(path, path[1:]))
    return seed, *path


def certified_pair(p, paths):
    first, second = (certified_path(p, path) for path in paths)
    assert first[-1] == second[-1] and first[-2] != second[-2]
    return first, second


def trial_witness(p):
    two_seed = 2**(4*p) + 1
    roots = [17]
    roots.extend(q for q in range(16*p + 1, TRIAL_ROOT_BOUND + 1, 16*p)
                 if pow(2, 4*p, q) == q - 1 and is_prime(q))
    seen = {}
    queue = deque()

    def add(path, multiplicity):
        q = path[-1]
        if multiplicity > 1:
            return path, path
        other = seen.get(q)
        if other is not None:
            if other[-2] != path[-2]:
                return other, path
            return None
        seen[q] = path
        queue.append(q)
        return None

    for source, q in [("3-seed", 41), *(("2-seed", q) for q in roots)]:
        seed = THREE_SEED if source == "3-seed" else two_seed
        witness = add((source, q), valuation(seed, q))
        if witness:
            return witness

    while queue:
        q = queue.popleft()
        for source, seed in (("2-seed", two_seed), ("3-seed", THREE_SEED)):
            if seed % q == 0:
                witness = add((source, q), valuation(seed, q))
                if witness:
                    return witness
        for r, multiplicity in factor_small(q + 1).items():
            if r > 3:
                witness = add((*seen[q], r), multiplicity)
                if witness:
                    return witness
    return None


def show(path):
    return " → ".join(map(str, path))


def check_fixed_seed():
    C, remainder = divmod(THREE_SEED, 2 * 41)
    assert remainder == 0 and C % 41 != 0 and C % 2 != 0
    assert len(str(C)) == 363
    assert pow(2, C-1, C) != 1 and not is_perfect_power(C)
    assert is_prime(41) and is_prime(7) and 7 in factor_small(41 + 1)
    assert is_prime(17) and pow(2, 4, 17) == 16
    print("Fixed seed: 3^764 + 1 = 2 * 41 * C363, C363 composite and not a perfect power")


def check_zero_budget_tree(forbidden):
    p = 41_947
    q = 2_013_457
    assert is_prime(p) and is_prime(q)
    assert all(p % r for r in forbidden)
    assert pow(2, 4*p, q) == q - 1
    assert pow(2, 8, q) != 1
    children = {
        q: {2: 1, 127: 1, 7927: 1},
        127: {2: 7},
        7927: {2: 3, 991: 1},
        991: {2: 5, 31: 1},
        31: {2: 5},
    }
    assert set(children).isdisjoint({5, 7, 17, 41})
    assert all(is_prime(r) and r % 3 == 1 and factor_small(r + 1) == factors
               for r, factors in children.items())
    odd_children = [s for F in children.values() for s in F if s > 3]
    assert sorted(odd_children) == sorted(set(children) - {q})
    assert all(THREE_SEED % r for r in children)
    assert all(pow(2, 4*p, r) != r - 1 for r in odd_children)
    print("Zero-3-cost tree verified at the admissible root 2013457, ord_q(2) = 8 * 41947")


def main():
    forbidden = tuple(d // 4 for d in D if d % 8 == 4)
    assert forbidden == (3, 5, 7, 13, 17, 19, 29, 31)
    assert all(is_prime(p) for p in forbidden)
    check_fixed_seed()
    check_zero_budget_tree(forbidden)
    print("Excluded directly by the residue list:", *forbidden)
    checked = tuple(p for p in primes_through(COFACTOR_BOUND) if p != 2 and p not in forbidden)
    assert (set(ADDITIONAL_PATHS) | set(ADDITIONAL_SQUARES)) <= set(checked)
    assert not (set(ADDITIONAL_PATHS) & set(ADDITIONAL_SQUARES))
    exclusions = {}
    for p in checked:
        if p in ADDITIONAL_SQUARES:
            path = certified_path(p, ADDITIONAL_SQUARES[p])
            assert (path[-2] + 1) % path[-1]**2 == 0
            witness = path, path
        elif p in ADDITIONAL_PATHS:
            witness = certified_pair(p, ADDITIONAL_PATHS[p])
        else:
            witness = trial_witness(p)
        if witness is not None:
            exclusions[p] = witness
    for p, (first, second) in exclusions.items():
        description = "square at " + show(first) if first == second else show(first) + " and " + show(second)
        print(f"{p}: {description}")
    survivors = sorted(set(checked) - exclusions.keys())
    print(f"Additional prime exclusions through {COFACTOR_BOUND}: {len(exclusions)}")
    print(f"Prime survivors through {COFACTOR_BOUND}: {len(survivors)}")
    print("Survivors:", *survivors)
    assert survivors
    print(f"With u > 1, the smallest remaining prime divisor of u is {survivors[0]}")
    print(f"Therefore a >= {4 * survivors[0]}.")


if __name__ == "__main__":
    main()
