"""Verify excluded dyadic levels using only modular powers and trial division."""
from pathlib import Path
from math import isqrt

ROOT = Path(__file__).resolve().parent
KERNEL = {2, 3, 5, 7, 19, 31, 223, 607}
SATURATED = {3: 5, 5: 19, 7: 223, 19: 607}
seen = set()
for filename in ('fermat_levels.tsv', 'fermat_extra.tsv'):
    for line in (ROOT / filename).read_text().splitlines():
        t, k, m, *path = map(int, line.split())
        q = k * (1 << m) + 1
        assert t not in seen and t >= 20
        seen.add(t)
        assert q % 3 == 1 and pow(2, 1 << t, q) == q - 1
        # All prime divisors of q are 1 modulo 2^(t+1), and q is below their minimum square.
        assert 1 < q < ((1 << (t+1)) + 1)**2
        source = q
        for i, r in enumerate(path):
            assert r >= 3 and all(r % d for d in range(2, isqrt(r)+1))
            assert (source + 1) % r == 0
            if i < len(path)-1:
                assert 25085 < r < 7340033
            elif r in KERNEL:
                assert r in SATURATED and source != SATURATED[r]
                assert (SATURATED[r]+1) % r == 0
            else:
                assert r < 2100
            source = r
print(f'{len(seen)} forbidden levels: ' + ', '.join(map(str, sorted(seen))))
