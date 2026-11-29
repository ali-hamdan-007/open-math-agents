from pathlib import Path
from sympy import isprime
for row in Path(__file__).with_name('large_levels.txt').read_text().splitlines():
    t,k,q=map(int,row.split())
    assert isprime(q) and q%3==2 and q==1+k*(2**(t+1))
    two=(q-1)&-(q-1)
    assert (q-1)//two < two
    a=next(a for a in range(2,500) if pow(a,(q-1)//2,q)==q-1)
    r=5
    for _ in range(t):
        r=r*r%(q*q)
    assert (r+1)%q==0 and (r+1)%(q*q)!=0
    print(t,a,(r+1)//q)
