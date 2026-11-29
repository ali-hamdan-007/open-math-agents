"""Refine the binary valuation bound using the explicit width-80 seed bound."""

from math import isqrt

SEED_LIMIT = 243 << 73
survivors = []

for level in range(71, 80):
    unit = 1 << (level + 2)
    for multiplier in range(1, (SEED_LIMIT - 2) // unit + 1):
        seed = multiplier * unit + 1
        if seed % 3 != 2:
            continue
        odd_multiplier = multiplier // (multiplier & -multiplier)
        if pow(2, odd_multiplier << level, seed) == seed - 1:
            survivors.append((level, multiplier, seed))

assert survivors == [
    (72, 67, 1265594217409064917270529),
    (72, 85, 1605604604175679372656641),
    (73, 5, 188894659314785808547841),
    (73, 29, 1095589024025757689577473),
]
for p in (5, 7, 13, 19, 53, 83, 587, 36353):
    assert p > 3 and all(p % d for d in range(2, isqrt(p) + 1))

_, _, seed = survivors[0]
assert (seed + 1) % 587 == 0 and (587 + 1) % 49 == 0

_, _, seed = survivors[1]
assert (seed + 1) % (19 * 53 * 9) == 0
assert (19 + 1) % 5 == (53 + 1) % 27 == (5 + 1) % 3 == 0

_, _, seed = survivors[2]
assert (seed + 1) % 49 == 0

_, _, seed = survivors[3]
assert (seed + 1) % (13 * 36353) == 0
assert (36353 + 1) % 83 == (13 + 1) % 7 == (83 + 1) % 7 == 0

print("All levels from 71 through 79 excluded. Therefore v2(a) <= 70.")
