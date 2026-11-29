"""Verify the divisibility obstructions on a/8. Run with Python 3."""
from functools import cache
from math import gcd, isqrt, prod
from pathlib import Path

big = 78919881726271091143763623681
certs = {}
for j, base in enumerate((47, 23, 22, 22)):
    # Prime divisors, with multiplicities, of this node minus one.
    fac = [2] * (8-j) + [3,3,5,7,13,17,97,193,241,673,65537,22253377]
    certs[big] = base, fac
    big = (big + 1) // 2

@cache
def prime(p):
    if p in certs:
        base, fac = certs[p]
        return (prod(fac) == p-1 and all(prime(q) for q in set(fac))
                and pow(base, p-1, p) == 1
                and all(gcd(pow(base,(p-1)//q,p)-1,p) == 1 for q in set(fac)))
    return p == 2 or (p >= 3 and p % 2 == 1
                      and all(p % k for k in range(3, isqrt(p)+1, 2)))

def impossible(p):
    if p in (13,37,61,127,151,1783):
        return True
    if p in (2,3,5,7,19,31,223,257):
        return False
    if any((p+1) % r == 0 for r in (3,5,7)):
        return True
    return any(r != 257 and (p+1) % (r*r) == 0 and prime(r)
               for r in range(3, isqrt(p+1)+1, 2))

data = Path(__file__).with_name('odd-exclusions.tsv').read_text().splitlines()
excluded = set()
for row in data:
    d, *chain = map(int, row.split())
    assert prime(d) and d % 2 and d not in excluded
    assert pow(256,d,chain[0]) == chain[0]-1
    assert all(prime(q) and q not in (2,257) for q in chain)
    assert all((q+1)%r == 0 for q,r in zip(chain,chain[1:]))
    assert impossible(chain[-1])
    excluded.add(d)
assert all(d in excluded for d in range(3, 41, 2) if prime(d))
print(f'{len(excluded)} prime divisors excluded from a/8; all odd primes through 37 excluded.')
