from collections import Counter
from itertools import product

from mod22 import counts

PROFILES = (
    ((1,2),(2,2),(4,2),(4,2)),
    ((3,1),(4,2),(4,2)),
    ((3,2),(4,2),(4,2)),
)

def placement_possible(excess,diagonals,profile):
    for places in product(range(0,8,2), repeat=len(profile)):
        projected_e = [0]*8
        projected_b = [0]*8
        for target,(e,b) in zip(places,profile):
            projected_e[target] += e
            projected_b[target] += b
        if all(projected_e[i] == excess[i] and projected_b[i] <= diagonals[i]
               for i in range(0,8,2)):
            return True
    return False

def run():
    excess_vectors = Counter()
    tally = Counter()
    for a in counts(7,4,11):
        for b in counts(13,4,11):
            mixed = [sum(a[j]*b[(i-j)%4] for j in range(4)) for i in range(4)]
            if mixed != [25,22,22,22]:
                continue
            tally["cross"] += 1
            n = [v for pair in zip(a,b) for v in pair]
            sums = [0]*8
            diagonals = [0]*8
            for i in range(8):
                sums[2*i%8] += n[i]*(n[i]-1)//2
                diagonals[2*i%8] += n[i]
                for j in range(i):
                    sums[(i+j)%8] += n[i]*n[j]
            excess = [x-22 for x in sums]
            excess_vectors[tuple(excess[::2])] += 1
            if min(excess)<0:
                continue
            tally["sum floor"] += 1
            for index,profile in enumerate(PROFILES,1):
                if placement_possible(excess,[20]*8,profile):
                    tally[f"profile {index}, excess only"] += 1
                if placement_possible(excess,diagonals,profile):
                    tally[f"profile {index}, with diagonals"] += 1
    print("even excess vectors",dict(sorted(excess_vectors.items())))
    print(dict(sorted(tally.items())))
    assert tally['cross'] == 16 and tally['sum floor'] == 12
    assert tally['profile 1, excess only'] == 4
    assert not any(tally[f"profile {i}, with diagonals"] for i in range(1,4))

if __name__ == "__main__":
    run()
