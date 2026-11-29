from itertools import combinations
from math import isqrt
from random import Random

def counts(a, m):
    e = [-2] * m
    b = [0] * m
    d = [0] * m
    for x, y in combinations(a, 2):
        e[(x + y) % m] += 1
    for x in a:
        b[(2 * x) % m] += 1
        for y in a:
            d[(x - y) % m] += 1
    return e, b, d

def check_identity(a, m):
    k = len(a)
    e, b, d = counts(a, m)
    s = sum(e)
    j = d[m // 2] // 2 if m % 2 == 0 else 0
    left = sum(ex * (4 * ex + 4 * bx - 2) for ex, bx in zip(e, b))
    right = (k - 4) * (k - 5) - 2 * j + sum((dx - 4) * (dx - 5) for dx in d[1:])
    assert left == right
    if min(e) >= 0:
        h = k // 2
        assert m <= h * h - (0 if k % 2 else h) + 1

rng = Random(1316)
for m in range(7, 105):
    for _ in range(50):
        check_identity(rng.sample(range(m), rng.randint(7, m)), m)

a37 = [0, 1, 6, 8, 10, 11, 14, 23, 26, 27, 29, 31, 36]
e, b, d = counts(a37, 37)
assert e[0] == 4 and e[1:] == [0] * 36
assert set(d[1:]) == {4, 5}

# Arithmetic in the order-13 quotient obstruction for m=65.
assert pow(2, 6, 13) == pow(8, 6, 13) == 12
assert (17 + 12 * 4) // 13 == 5 and (17 - 4) // 13 == 1
for r in range(1, 13):
    pairs = [(x, y) for x, y in combinations(range(1, 13), 2) if (x + y) % 13 == r]
    used = {z for pair in pairs for z in pair}
    assert len(pairs) == 5 and used == set(range(1, 13)) - {r, 7 * r % 13}
print("Energy identity, parity bounds, 37-element modulus baseline, and order-13 quotient checks passed.")

for k, m, p, period, multiplier in [(14, 43, 43, 7, 7), (16, 57, 19, 9, 18), (18, 73, 73, 9, 72)]:
    assert m % p == 0 and pow(2, period, p) in {1, p - 1}
    assert pow(2 * k, period, p) == multiplier != 1
    disc = 8 * (k // 2) - 15
    root = isqrt(disc)
    if root * root == disc:
        roots = [x for x in [(1 - root) // 2, (1 + root) // 2] if x % p == k % p]
        assert roots == [-3] and k + (p - 1) * roots[0] == -2 * p
print("Cyclotomic equality exclusions checked for (14,43), (16,57), (18,73).")
