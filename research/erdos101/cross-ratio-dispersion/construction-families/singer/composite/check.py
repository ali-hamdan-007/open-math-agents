from collections import Counter
from itertools import combinations
from math import isqrt, prod


def counts(A, modulus):
    return Counter((a+b) % modulus for a,b in combinations(A, 2))


def prime(p):
    return p > 1 and all(p % i for i in range(2, isqrt(p)+1))


q = 27967
primes = (3, 7, 31, 73, 109, 151)
assert prime(q) and all(map(prime, primes))
assert q*q+q+1 == prod(primes) and 8*q-7 == 473**2
assert q % 73 in (8, 64)
assert pow(2, 9, 73) == 1 and pow(2, 3, 73) != 1
assert pow(4*(q+1), 9, 73) == 72
k = 2*q+2
for p, x, n0, n1 in zip(primes, (-236,237,-236,237,237,-236),
                          (18488,8194,1576,1000,748,136),
                          (18724,7957,1812,763,511,372)):
    assert x*x-x == 2*q-2 and k-x == p*n1 and n0 == n1+x

D = {0, 1, 3}
A = D | {(5-a) % 7 for a in D}
assert min(counts(A,7)[t] for t in range(7)) >= 2

perfect = disjoint = double = 0
for tail in combinations(range(1,21),4):
    D = {0, *tail}
    if len({(a-b) % 21 for a in D for b in D if a != b}) != 20:
        continue
    perfect += 1
    for s in range(21):
        A = D | {(s-a) % 21 for a in D}
        if len(A) != 10:
            continue
        disjoint += 1
        reps = counts(A,21)
        double += all(reps[t] >= 2 for t in range(21))
assert (perfect, disjoint, double) == (10,60,0)
print('q=27967 projections verified; q=2 witness verified; q=4 counts:', perfect, disjoint, double)
