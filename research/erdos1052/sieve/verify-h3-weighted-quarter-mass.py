"""Standalone rational certificate for 4R_1 + 3R_2 > 1 in Erdős 1052 H3."""

from fractions import Fraction as Q
from functools import cache
from math import factorial, isqrt, prod

CUTOFF = 100_000
BASE_CHAIN_BOUND = Q(25 * 14, 12 * 13)
H = Q(1, 4)
LAMBDA = Q(3, 4)


@cache
def prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n) + 1))


def chi(p):
    assert p % 3 != 0
    return 1 if p % 3 == 1 else -1


def smooth_values(primes):
    values = [1]
    for p in primes:
        extended = []
        for d in values:
            while d <= CUTOFF:
                extended.append(d)
                d *= p
        values = extended
    return values


def chain_weight(p):
    # Parents are (6j+2)p-1. Skipping multiplier 2 gives parent >= 8p-1.
    if p == 19:
        after_73 = Q(2, 582)  # 2*73-1 = 145 is composite
        after_37 = max(Q(2, 294), Q(1, 73) + after_73)
        return Q(1, 19) + max(Q(2, 150), Q(1, 37) + after_37)
    if p == 31:
        after_61 = Q(2, 486)  # 2*61-1 = 121 is composite
        return Q(1, 31) + max(Q(2, 246), Q(1, 61) + after_61)
    for k in range(2, 146, 6):
        if prime(k*p-1):
            break
    else:
        k = 146
    return Q(1, p) + Q(2, k*p - 2)


def fixed_bound(core):
    m = prod(Q(p, p-1) for p in core)
    j = prod(Q(p, p-chi(p)) for p in core)
    bound = BASE_CHAIN_BOUND * (m + j/3) / 2
    for d in smooth_values((2, *core)):
        if d % 2 or d % 3 != 2:
            continue
        p = d-1
        cap = BASE_CHAIN_BOUND / d
        use = min(cap, chain_weight(p)) if p >= 13 and p not in core and prime(p) else 0
        bound -= cap-use
    return bound, m, j


def exp_upper(x):
    assert -1 < x < 1
    if x < 0:
        return 1 / sum((-x)**i / factorial(i) for i in range(7))
    return sum(x**i / factorial(i) for i in range(5)) + x**5 / (120 * (1-x/6))


def endpoints(fixed, b):
    core = (5, *fixed)
    w0, m, j = fixed_bound(core)
    residual = H - sum((1 if chi(p) == 1 else LAMBDA) * Q(1, p) for p in fixed)
    assert residual >= 0
    c = 1 + Q(1, 2*(b-1))
    k = 1 - Q(1, 2*b)
    s = Q(b-1, b*b)
    d0 = 2 * min(b, 257)
    chain_per_d = Q(d0, d0-1) + Q(d0, d0-2)
    zfactor = Q(257, 256)
    base = (1 + Q(1, 2**16)) * (1 + Q(1, 257**2)) * prod(1 + Q(1,p*p) for p in core)
    for t in (0, residual / LAMBDA):
        x = exp_upper(c*(residual + (1-LAMBDA)*t))
        y = exp_upper(c*(residual - LAMBDA*t) - k*t)
        w = w0 + chain_per_d * (m*(zfactor*x-1) + j*(zfactor*y-1)/3) / 2
        assert 0 <= w < 1
        yield base * (1+s*(x-1)) * exp_upper(w)


def ceil12(x):
    return -(-x.numerator * 10**12 // x.denominator)


def main():
    primes = [p for p in range(7, 90) if prime(p)]
    assert len(primes) == 21 and primes[-1] == 89
    cases = [((p,),b) for p,b in zip(primes,primes[1:])] + [((),89)]
    results = []
    for f,b in cases:
        for i,x in enumerate(endpoints(f,b)):
            assert x < 2, (f,b,i)
            results.append((x,f,i))
    for i in (0,1):
        x,f,_ = max(row for row in results if row[2] == i)
        print(f'endpoint {i}, max at {f or "all primes >= 89"}, abundancy <= {ceil12(x)}/10^12')
    print(f'{len(cases)} regions, {len(results)} exact endpoint bounds below 2')


if __name__ == '__main__':
    main()
