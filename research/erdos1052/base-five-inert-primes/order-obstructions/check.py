"""Verify the reported exclusion witnesses with exact arithmetic."""
from math import gcd, isqrt, prod
from pathlib import Path


def prime(p):
    return p > 1 and all(p % d for d in range(2, isqrt(p) + 1))


def assert_order(p, order):
    assert (p - 1) % order == 0 and pow(5, order, p) == 1
    residue = order
    for d in range(2, isqrt(order) + 1):
        if residue % d:
            continue
        assert pow(5, order // d, p) != 1
        while residue % d == 0:
            residue //= d
    if residue > 1:
        assert pow(5, order // residue, p) != 1


for power, p, d in [(1, 2477, 619), (2, 2777, 347), (18, 433586177, 827)]:
    assert prime(p) and prime(d)
    assert p % 75 == 2
    assert (p - 1) % 2**(power + 2) == 2**(power + 1)
    assert_order(p, 2**(power + 1) * d)
    assert pow(5, 2**power * d, p) == p - 1
    assert pow(5, p - 1, p * p) != 1
    assert gcd(d, prod(q for q in range(3, 200, 2) if prime(q))) == 1
    print(f"v2(e)={power}: {p=} certifies {d} does not divide e/2^{power}")

for file in Path(__file__).resolve().parent.glob("sieve*.out"):
    lines = file.read_text().splitlines()
    for line in lines[:-1]:
        p, mod3, mod25, order = map(int, line.split())
        assert prime(p) and p % 3 == mod3 and p % 25 == mod25
        assert pow(5, p - 1, p * p) == 1
        assert_order(p, order)
        assert mod3 != 2 or order % 4 != 0
    assert len(lines) - 1 == int(lines[-1].split()[-1])
    print(file.name, lines[-1])

published_candidates = [
    (20771, 2, 21, 10385),
    (40487, 2, 12, 40486),
    (53471161, 1, 11, 13367790),
    (1645333507, 1, 7, 1645333506),
    (6692367337, 1, 12, 6692367336),
    (188748146801, 2, 1, 11796759175),
]
for p, mod3, mod25, order in published_candidates:
    assert prime(p) and p % 3 == mod3 and p % 25 == mod25
    assert pow(5, p - 1, p * p) == 1
    assert_order(p, order)
    assert pow(5, order, p * p) == 1
    assert mod3 != 2 or order % 4 != 0
    print(f"published candidate: {p=} {mod3=} {mod25=} {order=}")

bound = 150000 * prod([2, 3, 5, 7, 11, 13, 17, 19, 23, 29])
assert bound == 970453984500000
assert 5**42 + 1 < 2 * bound**2

rank_two_pairs = [
    (1, (2477, 619), (3677, 919), 568861),
    (2, (2777, 347), (7577, 947), 328609),
]
small_odd_primes = prod(p for p in range(3, 200, 2) if prime(p))
for power, first, second, product in rank_two_pairs:
    assert first[0] != second[0] and gcd(first[1], second[1]) == 1
    assert product == first[1] * second[1]
    assert gcd(product, small_odd_primes) == 1
    for p, d in (first, second):
        assert prime(p) and d > 1 and d % 2 == 1
        assert p % 75 == 2
        assert p % 2**(power + 2) == 1 + 2**(power + 1)
        assert_order(p, 2**(power + 1) * d)
        assert pow(5, 2**power * d, p) == p - 1
        assert pow(5, p - 1, p * p) != 1
    print(f"rank two: v2(e)={power} excludes {product} from dividing e/2^{power}")
