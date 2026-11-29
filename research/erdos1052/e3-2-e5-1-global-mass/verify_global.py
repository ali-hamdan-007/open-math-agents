"""Exact rational certificate for sum_{r in S, r != 3} 1/(r-1) > 1/12."""
from fractions import Fraction as F
from functools import cache
from math import isqrt

CUTOFF = 10**6
primes = bytearray(b'\x01') * (CUTOFF + 1)
primes[:2] = b'\x00\x00'
for p in range(2, isqrt(CUTOFF) + 1):
    if primes[p]:
        primes[p*p::p] = b'\x00' * ((CUTOFF - p*p)//p + 1)

@cache
def mass(q):
    best = F(0)
    m = 2
    while True:
        p = m*q - 1
        tail = F(2, p-1)
        if p > CUTOFF or tail <= best:
            x = F(1,q)
            return x-x*x/2+x**3/3 + max(tail,best)
        if primes[p] and p % 5 != 4:
            best = max(best, mass(p))
        m += 6

j = 3
pure = F(0)
while (q := 2**j-1) <= CUTOFF:
    if primes[q] and q % 5 != 4:
        pure += mass(q)
    j += 2
pure += F(8, 3*(2**j-2))
pure_bound = F(277469,10**6)
assert pure <= pure_bound
T = F(1,12)
exp_upper = 1 + T + T*T/(2*(1-T/3))
full_bound = pure_bound + F(1,2048) + F(18,19**2)*T + F(17,12)*(exp_upper-1)
log_lower = F(2,5) + F(2,3*125) + F(2,5*3125)
assert full_bound < log_lower
print('pure bound',pure_bound)
print('full upper',full_bound)
print('log lower',log_lower)
print('strict difference',log_lower-full_bound)
singleton_13 = pure_bound + F(1,2048) + F(1,169) + F(13,108)
assert singleton_13 < log_lower
print('singleton 13 strict difference',log_lower-singleton_13)
