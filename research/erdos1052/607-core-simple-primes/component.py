"""Check exact primality witnesses and valuation obstructions for the 16 prices."""
from functools import cache
from math import gcd,isqrt,prod
import json
from pathlib import Path
from all_two import survive,core
D=json.loads(Path(__file__).with_name('component_data.json').read_text())
P={p for mask,ps in survive.items() if 3967 not in mask for p in ps}
assert set(map(int,D['paths']))==P
@cache
def prime(p):
    if p<10**6:
        return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
    root,F=D['lucas'][str(p)]
    fac={int(q):int(e) for q,e in F.items()}
    assert all(e>=1 and prime(q) for q,e in fac.items())
    assert prod(q**e for q,e in fac.items())==p-1
    return (pow(root,p-1,p)==1 and
            all(gcd(pow(root,(p-1)//q,p)-1,p)==1 for q in fac))
for p in sorted(P):
    for h,path in enumerate(D['paths'][str(p)]):
        assert len(D['paths'][str(p)])==4 and path
        assert all(prime(q) for q in path)
        assert pow(p,2**h,path[0])==path[0]-1
        for q,x in zip(path,path[1:]):
            assert q!=p and (q<114689 or q%3!=2 or q%512!=1)
            assert (q+1)%x==0
        z=path[-1]
        assert z in core.OCCUPIED or (z<2100 and z not in core.SMALL)
        if z in core.OCCUPIED:
            parent=path[-2] if len(path)>1 else p
            assert parent not in (5,19,223,607)
print('16 prices; all 64 exponent classes excluded, forcing 16 | v_p(n).')
