from collections import Counter
from itertools import combinations
from math import isqrt

def square(x):
    return x >= 0 and isqrt(x)**2 == x

def five_condition(h):
    return square(8*h-15) or ((8*h-19)%5 == 0 and square((8*h-19)//5))

for h in range(2,10000,2):
    if h%30 in (22,28):
        assert (h*h+1)%5 == 0 and not five_condition(h)

assert five_condition(8)
assert pow(2,6,13) == pow(8,6,13) == 12
assert (17+12*4)//13 == 5 and (17-4)//13 == 1
for r in range(1,13):
    pairs = [(a,b) for a,b in combinations(range(1,13),2) if (a+b)%13 == r]
    assert len(pairs) == 5
    assert {a for pair in pairs for a in pair} == set(range(1,13))-{r,(r*7)%13}

for m, representatives in [(17,[1,2,4,8]),(37,[1,6,8,10,11,14])]:
    B = {0,*representatives,*((-a)%m for a in representatives)}
    counts = Counter((a+b)%m for a,b in combinations(B,2))
    assert counts == {s:(len(representatives) if s==0 else 2) for s in range(m)}
print('Progressions, quotient arithmetic, pair partitions and positive templates checked.')
