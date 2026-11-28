"""Produce a simple-prime H3 support with product (1+1/p)>2.

The proof uses only the integer inequalities and flags in this script. All
arrays are scratch data. Runtime is a few seconds with CPython.
"""
from math import isqrt

LIMIT = 15_000_000
SCALE = 1 << 60


def certificate():
    prime = bytearray(b'\x01') * (LIMIT + 1)
    prime[:2] = bytes(2)
    for d in range(2, isqrt(LIMIT) + 1):
        if prime[d]:
            prime[d * d::d] = bytes((LIMIT - d * d) // d + 1)
    forbidden = bytearray(LIMIT + 1)
    selected = bytearray(LIMIT + 1)
    count = cost = 0
    lower = SCALE
    for p in range(13, LIMIT + 1, 6):
        if not prime[p] or forbidden[p]:
            continue
        selected[p] = 1
        count += 1
        cost += ((p + 1) & -(p + 1)).bit_length() - 1
        lower = lower * (p + 1) // p
        if lower > 2 * SCALE and (cost - count) % 2 == 1:
            last = p
            break
        # A larger selected prime x with p | x+1 has x=(6i+2)p-1.
        # Reserve at most one such prime, subject to p^2 not dividing x+1.
        reserved = False
        for x in range(2 * p - 1, LIMIT + 1, 6 * p):
            if prime[x] and not forbidden[x]:
                if reserved or (x + 1) % (p * p) == 0:
                    forbidden[x] = 1
                else:
                    reserved = True
    else:
        raise ValueError('certificate exhausted its range')
    # Check the claimed capacity property independently on the final selection.
    for p in range(13, last + 1, 6):
        if selected[p]:
            parents = [x for x in range(2*p-1, last + 1, 6*p) if selected[x]]
            assert len(parents) <= 1
            assert all((x + 1) % (p * p) != 0 for x in parents)
    print(f'count={count} last={last} dyadic_cost={cost}')
    print(f'product_lower_bound={lower}/{SCALE} > 2')
    print(f'cost_minus_count_odd={(cost-count) % 2 == 1}')


if __name__ == '__main__':
    certificate()
