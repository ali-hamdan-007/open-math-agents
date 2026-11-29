from itertools import combinations
from math import isqrt
bases = 0
for a in combinations(range(10), 7):
    r = [0]*10
    for x,y in combinations(a, 2):
        r[(x+y)%10] += 1
    if min(r)<2:
        continue
    t, = (i for i,n in enumerate(r) if n>2)
    assert r[t]==3 and sum(2*x%10==t for x in a)==1
    assert all((t-x)%10 in a for x in a)
    bases += 1
assert bases==20
for j in range(1000):
    v=41+510*j
    h=(v*v+3)//4
    k=2*h+1
    m=h*h+1
    assert h%2==1 and 4*h-3==v*v and m%5
    assert h%51==13 and m%17==0 and pow(2*k,4,17)==13
    assert isqrt(8*h-15)**2!=8*h-15
print('20/120 small bases verified; 1000 family instances checked')
