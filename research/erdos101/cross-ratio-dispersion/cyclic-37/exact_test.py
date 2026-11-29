from itertools import combinations
from math import lcm

BASE = (0, 1, 36, 6, 31, 8, 29, 10, 27, 11, 26, 14, 23)


def verify_layers():
    counts = [0] * 37
    for i, j in combinations(BASE, 2):
        counts[(i + j) % 37] += 1
    assert counts == [6] + [2] * 36


def verify_pair(p, D, i, j, targets):
    a, b = (z * pow(D, -1, p) % p for z in (i, j))
    d = (D // (i-j)) % p
    branches = [0, 0, 0]
    for s, t in targets:
        x0 = d * (t - b*s) % p
        x1 = (x0 - d) % p
        branch = 0 if x0 <= s else 1 if x1 > s else 2
        x = x1 if branch == 1 else x0
        y = (s - x) % p
        assert branch != 2 or y >= p-d
        high = a*x % p + b*y % p - (branch == 2)
        assert (x+y+p*high) % (p*p) == s+p*t
        branches[branch] += 1
    return branches


if __name__ == '__main__':
    verify_layers()
    # Exact enumeration for all 78 pairs and all 101² target second coordinates.
    # Signed shifts use their residues mod 101. This is also a valid finite
    # version of the construction when p < D, with endpoint width max(d).
    D = lcm(*range(1, 13))
    total = [0, 0, 0]
    for j, i in combinations(range(13), 2):
        scores = verify_pair(101, D, i, j,
                             ((s,t) for s in range(101) for t in range(101)))
        total = [a+b for a,b in zip(total, scores)]
    assert min(total) > 0
    print('101² targets for each of 78 base pairs; branch counts', total)
    # At a prime above D, check the no-carry, fallback and patch boundaries.
    p = 65537
    for j, i in combinations(range(13), 2):
        d = D // (i-j)
        b = j*pow(D, -1, p) % p
        targets = ((s, (b*s + pow(d,-1,p)*x) % p)
                   for s in [0,1,d,p-d,p-2,p-1]
                   for x in {0,1,s,p-1,(s+1)%p,(s+d)%p,(s+d+1)%p})
        verify_pair(p,D,i,j,targets)
    print('65537 boundary fixtures passed')
