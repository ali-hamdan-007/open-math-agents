"""Exact checks for the fixed-core example, using only the Python standard library."""
from fractions import Fraction
from math import gcd, isqrt, prod

OLD = (3, 7, 11, 13, 19, 37, 79, 109, 157, 313)
Q = (2**31 - 1, 2**61 - 1)
P = (1769526525127, 6382573449503504856367)
T = (56624848804063, 3267877606145794486459903)
AUX = 2**17 - 1
TOP = 32399156622611270241964883782325400511696118237506381865968902078463
PAD = 2**521 - 1
TESTS = (3, 5, 7, 11, 13, 17, 19, 23, 29)


def valuation(n, p):
    exponent = 0
    while n % p == 0:
        n //= p
        exponent += 1
    return exponent


def gaussian_pow(z, e, n):
    a, b = 1, 0
    x, y = z
    while e:
        if e % 2:
            a, b = (a*x-b*y) % n, (a*y+b*x) % n
        x, y = (x*x-y*y) % n, 2*x*y % n
        e //= 2
    return a, b


def certify_prime(n, factors, known):
    """For each prime l|n exhibit the full (n+1)-part in the norm-one group
    over F_l[i], whose size is l-1 or l+1. Together these tests imply n<=l.
    """
    assert n % 4 == 3 and all(q in known for q in factors)
    assert prod(q**e for q, e in factors.items()) == n+1
    unproved = set(factors)
    for b in range(1, 512):
        den = b*b+1
        if gcd(den, n) != 1:
            continue
        inv = pow(den, -1, n)
        z = (b*b-1)*inv % n, (2*b)*inv % n
        if gaussian_pow(z, n+1, n) != (1, 0):
            continue
        for q in unproved.copy():
            x, y = gaussian_pow(z, (n+1)//q, n)
            if gcd(gcd(x-1, y), n) == 1:
                unproved.remove(q)
        if not unproved:
            known.add(n)
            return
    raise AssertionError((n, unproved))


def main():
    small = {p for p in range(2, 325) if all(p % i for i in range(2, isqrt(p)+1))}
    assert set(OLD) | set(TESTS) <= small
    known = set(small)
    for e in (17, 31, 61, 521):
        certify_prime(2**e-1, {2:e}, known)
    certify_prime(P[0], {2:3,103:1,Q[0]:1}, known)
    certify_prime(P[1], {2:4,173:1,Q[1]:1}, known)
    certify_prime(T[0], {2:5,P[0]:1}, known)
    certify_prime(T[1], {2:9,P[1]:1}, known)
    certify_prime(TOP, {2:69,31:1,73:1,T[0]:1,T[1]:1,AUX:1}, known)
    S = OLD + (AUX,) + Q + P + T + (TOP, PAD)
    assert len(S) == len(set(S)) and set(S) <= known and 5 not in S
    core = 625
    a = sum(valuation(s+1, 2) for s in S)
    assert a == 738
    u = (2**a+1)*(core+1)
    assert max(S) <= u and min(S) >= 3
    n = 2**a*core*prod(S)
    sigma = u*prod(s+1 for s in S)
    n0 = 2**18*core*prod(OLD)
    assert (2**18+1)*(core+1)*prod(s+1 for s in OLD) == 2*n0
    for r in (2, 5) + S:
        assert valuation(sigma, r) == valuation(2*n, r) - int(r in (TOP, PAD))
    for r in small:
        if r <= 29:
            assert valuation(sigma, r) == valuation(2*n, r)
    assert 31 not in S and sigma % 31 == 0 and 2*n % 31
    marked = set()
    for p in S:
        witness = any(q>3 and (q+1)&q==0 and (1+p)%q==0 for q in S)
        if witness and u%p and any(t>p and (t+1)%p==0 for t in S) and all((p+1)%r for r in TESTS):
            marked.add(p)
    assert set(P) == marked
    abundance = Fraction(sigma, n)
    assert 2 < abundance < Fraction(200001, 100000)
    print('Core c =',core,'; a =',a,'; |S| =',len(S))
    print('Marked primes:',*sorted(marked))
    print('All internal valuations exact except at TOP and PAD, each deficient by one.')
    print('Exact at every prime through 29; first exterior mismatch at 31.')
    print('2 < abundance < 2.00001 checked in rational arithmetic.')
    print('Every support prime has an elementary primality certificate.')


if __name__ == '__main__':
    main()
