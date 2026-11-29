"""Verify the recorded Fermat-layer obstructions with exact integer arithmetic."""
import json
from functools import cache
from math import gcd, isqrt
from pathlib import Path

data = json.loads(Path(__file__).with_name('dyadic-layers.json').read_text())

@cache
def prime(p):
    if p == 2:
        return True
    assert p > 2 and p % 2
    F = 1
    seen = set()
    for q,e,a in data['primes'][str(p)]:
        assert q not in seen and 2 <= q < p and e > 0
        seen.add(q)
        assert prime(q) and pow(a,p-1,p)==1
        assert gcd(pow(a,(p-1)//q,p)-1,p)==1
        F *= q**e
    # Pocklington: every prime divisor of p is 1 mod F, and F>sqrt(p).
    assert (p-1)%F == 0 and F**2>p
    return True

for key, rows in sorted(data['layers'].items(),key=lambda kv:int(kv[0])):
    h=int(key)
    for q,r in rows:
        assert q>1 and pow(2,1<<h,q)==q-1
    if len(rows)==2:
        x,y=[q for q,r in rows]
        assert x%3==y%3==2 and gcd(x,y)==1
    else:
        (q,r),=rows
        assert q>607 and q%3==1 and prime(q) and (q+1)%r==0
        assert 2<r<2100 and r not in {31,223,607}
        assert all(r%k for k in range(2,isqrt(r)+1))
print('Excluded dyadic levels:', ', '.join(sorted(data['layers'],key=int)))
