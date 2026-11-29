from itertools import combinations

v = 21
perfect = 0
max_min = 0
for side in combinations(range(v), 5):
    differences = {(a - b) % v for a in side for b in side if a != b}
    if len(differences) != v - 1:
        continue
    perfect += 1
    basis = set(side) | {(-a) % v for a in side}
    counts = [0] * v
    for a, b in combinations(basis, 2):
        counts[(a + b) % v] += 1
    max_min = max(max_min, min(counts))
print(perfect, max_min)
assert (perfect, max_min) == (42, 1)
