"""Rule out a finite remaining simple support covered by at most two unary chains."""
from fractions import Fraction
from math import isqrt, prod

MANDATORY = {3, 5, 7, 19, 31, 223, 607}
LIMIT = 11_000
# v_257(2^a+1)=1.  Only the 4111 anchor can pay another fixed unit.
# Hence two heads must include one with v_257(p+1)>=15, since e>=32.
# Discard this chain with its full rigorous abundancy upper bound.
GIANT_BOUND = 1 + Fraction(2, 257**15 - 2)
EXTRA = (1 + Fraction(1, 2**24)) * (1 + Fraction(1, 257**32)) * GIANT_BOUND

def prime(n):
    return n >= 2 and all(n % r for r in range(2, isqrt(n)+1))

def least_candidates(core, abundance):
    """All odd divisors of the least candidate's shift occur in the fixed core."""
    consumed = {q for q in core for p in core if (p+1) % q == 0}
    for p in range(3, LIMIT+1, 2):
        if p in core or p == 257 or not prime(p):
            continue
        if abundance * Fraction(p+1, p) >= 2:
            continue
        if abundance * EXTRA * Fraction(p+1, p-1) < 2:
            continue
        x = p+1
        for q in (2,257):
            while x % q == 0:
                x //= q
        for q in core - consumed:
            if x % q == 0:
                x //= q
        if x == 1:
            yield p

def check_tail(anchor, abundance, start):
    # E = product from the prime strictly above start onwards.
    # Then T = start*(1-1/E) is the sum of distinct negative powers of two.
    prefix = abundance * Fraction(start+1, start)
    lo = start*(1-prefix*EXTRA/2)
    hi = start*(1-prefix/2)
    assert 0 < lo <= hi < 1
    prev = 0
    p = start
    for pos in range(1,65):
        left = (2**pos * lo) // 1
        right = (2**pos * hi) // 1
        assert left == right, "additional exponent information needed"
        if left % 2:
            p = 2**(pos-prev)*p-1
            prev = pos
            if not prime(p):
                divisor = next(r for r in range(2,isqrt(p)+1) if p%r == 0)
                print(f"anchor {anchor}, least {start}, bit {pos}: "
                      f"forced {p} = {divisor} * {p//divisor}")
                return p,divisor
    raise AssertionError("no obstruction found")

for anchor, expected in [(3967, {7933:(15865,5),8191:(131047,7)}),
                         (4111, {8191:(65523,3),8221:(16441,41)})]:
    core = MANDATORY | {anchor}
    abundance = prod(Fraction(q+1,q) for q in core)
    assert abundance*EXTRA < 2
    assert abundance*EXTRA*Fraction(LIMIT+2,LIMIT) < 2
    options = set(least_candidates(core,abundance))
    assert options == set(expected), options
    for start in sorted(options):
        assert check_tail(anchor,abundance,start) == expected[start]
