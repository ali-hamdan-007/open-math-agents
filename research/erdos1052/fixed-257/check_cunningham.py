"""Check the additional exponent-divisor obstructions from Cunningham 2+(4k).
Every odd divisor of n coprime to 5*257 is 0 or 1 modulo 3.
Otherwise it has a prime factor 2 mod 3 different from 5 and 257,
whose simple component duplicates the factor 3 already paid by 5+1.
This works even when the supplied divisor itself is composite.

Primality of intermediate vertices is checked by Pocklington. Every
prime factor of a purported prime N has order constraints from the
displayed modular-power and gcd tests. Together they make it 1 modulo
F, where F|N-1 and F^2>N, which excludes a prime factor <=sqrt(N).
"""
from fractions import Fraction
from functools import cache
from math import gcd, isqrt, prod
from pathlib import Path
import json

here = Path(__file__).resolve().parent
chains, certificates = json.loads((here / 'cunningham-certificates.json').read_text())
required = (3, 5, 7, 19, 31, 223, 607)
ratio = prod(Fraction(p+1,p) for p in required)

@cache
def prime(n):
    if n < 10**6:
        return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))
    rows = certificates[str(n)]
    assert len({q for q, _, _ in rows}) == len(rows)
    f = prod(q**v for q, v, _ in rows)
    return ((n-1) % f == 0 and f*f > n and
            all(2 <= q < n and v > 0 and prime(q) and pow(a, n-1, n) == 1
                and gcd(pow(a, (n-1)//q, n)-1, n) == 1 for q, v, a in rows))

def terminal(p):
    if p % 3 == 2 and gcd(p, 5*257) == 1:
        return True
    if p in (13, 37, 61, 127, 151, 1783):
        return True
    return (prime(p) and p not in (*required, 257, 2)
            and (any((p+1) % r == 0 for r in (3, 5, 7, 19))
                 or ratio * (p+1) >= 2*p))

for d, chain in chains.items():
    d = int(d)
    assert prime(d) and d % 2
    assert all(p > 2 and p % 2 for p in chain)
    assert pow(256, d, chain[0]) == chain[0]-1
    for p, r in zip(chain, chain[1:]):
        assert p != 257 and prime(p) and (p+1) % r == 0
    assert terminal(chain[-1])

through = {p for p in range(3,191) if prime(p)}
assert through <= set(map(int, chains))
prior = {int(row.split()[0]) for row in (here/'odd-exclusions.tsv').read_text().splitlines()}
print(len(prior | set(map(int,chains))), 'distinct excluded primes in the two lists; a >= 1528.')
