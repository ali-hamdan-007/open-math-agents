from fractions import Fraction as Q
from math import prod

from chain_certificate import (FERMAT_FACTORS, GAP, LIMIT, SMALL, ceil_scaled,
                               make_weights, primes_through)


def fixed_support_simple(prime, r, has_7927):
    assert 2 * 1899**2 > LIMIT + 1
    products = tuple(prod(p for i, p in enumerate((19, 991, 1783)) if (mask >> i) & 1) for mask in range(8))
    allowed = bytearray(LIMIT+1)
    for p in SMALL:
        allowed[p] = 1

    def mark(factor):
        for v in products:
            d = 2 * v * factor
            while d <= LIMIT + 1:
                q = d-1
                if (q >= 1899 and q % 6 == 1 and prime[q] and q != r
                        and ((q != 7927 or has_7927) and (not has_7927 or d % 991 != 0 or q == 7927))):
                    allowed[q] = 1
                d *= 2

    mark(1)
    mark(r)
    for p in range(1903, LIMIT + 1, 6):
        if allowed[p]:
            mark(p)
    return allowed


def main():
    prime = primes_through(LIMIT)
    survivors = [3181,3331,3391,3709,3769,4159,4231,4261,4951]
    unresolved = []
    for r in survivors:
        for has_7927 in (False, True):
            allowed = fixed_support_simple(prime, r, has_7927)
            tail, singleton = make_weights(allowed)
            fixed = sum(tail(q) for q in (19,991,1783))
            fixed += sum(Q(1,q)+tail(q) for q in (8191,131071,524287))
            fixed += Q(1,2**28)+Q(1,2**128)
            k=Q(r,r-1)
            coefficient=Q(4,3)*k
            fermat_euler=prod(Q(p,p-1) for p in FERMAT_FACTORS)
            kernel=coefficient*((k-1)-Q(1,r)+k*(fermat_euler-1))
            repeat=sum(Q(1,p*p) for p in (*FERMAT_FACTORS,r))
            upper=fixed+singleton(r)+kernel+repeat
            print(r, has_7927, ceil_scaled(upper, 10**12), 'closed' if upper < GAP else 'open', sum(allowed))
            if upper >= GAP:
                unresolved.append((r, has_7927))
    assert unresolved == [(3181, False), (3181, True), (3331, True), (3391, True), (3709, True), (3769, True)]

if __name__ == '__main__': main()
