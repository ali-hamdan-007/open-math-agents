"""Small cycle residue checks. Run with Python 3; no third-party packages."""
from math import isqrt

def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))

def v2(n):
    return (n & -n).bit_length() - 1

for m, rows in [(8, [293, 557]), (16, [857, 1193])]:
    values = [b for b in range(75*m) if b % 3 == 2 and
              b % m == 1 + m//2 and b % 25 in (7,18)]
    assert values == rows
    print('modulus',75*m,'classes',values)

b, e, f = 1493, 746, 2
assert prime(b) and prime(373) and e//2 == 373
assert (b%3, b%25, e%4, f%4) == (2,18,2,2)
assert pow(5,e,b) == b-1 and pow(b,f,25) == 24
assert e % b and f % 5 and v2(b-1) == v2(e)+1
assert pow(5,b-1,b*b) == 771882
print('partial cycle', (b,e,f), 'base-5 Wieferich residue', pow(5,b-1,b*b))
