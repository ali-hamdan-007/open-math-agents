"""Run with Python 3 and SymPy. No input files or network access."""
from collections import Counter
from functools import cache
from math import prod

from sympy import divisors, factorint, isprime, mobius, n_order


def check_small_blocks():
    tested = 0
    for m in range(1, 52, 2):
        blocks = {}
        for d in divisors(m):
            block = (4**d + 1) // prod(b for i, b in blocks.items() if d % i == 0)
            blocks[d] = block
            squarefree = int(mobius(d) != 0)
            residue = 5 if d == 1 else 13 if squarefree else 1
            assert block % 24 == residue
            factors = factorint(block)
            h = sum(e for q, e in factors.items() if q % 24 == 13)
            y = sum(e for q, e in factors.items() if q % 24 == 5)
            for x in range(h + 1):
                assert abs(max(0, h - squarefree) - 2*((h-x)//2)) <= 2*x + y
            for q, e in factors.items():
                if e == 1 and (4**m + 1) % (q*q) != 0:
                    assert n_order(-4, q) == d
            tested += 1
        assert prod(blocks.values()) == 4**m + 1
    print(f"Checked {tested} divisor blocks for the 26 odd m up to 51.")


@cache
def descent(p):
    assert isprime(p) and p % 3 == 1
    visits = Counter([p])
    for r, e in factorint(p + 1).items():
        if r > 2:
            assert e == 1
            visits.update(descent(r))
    return visits


def check_collision():
    p, q = 2036037358573, 63117158115733
    d = 509009339643
    for r in (p, q):
        assert isprime(r) and r % 24 == 13 and (r-1) % d == 0
        assert pow(-4, d, r) == 1
        assert all(pow(-4, d//ell, r) != 1 for ell in factorint(d))
    left, right = descent(p), descent(q)
    common = sorted(left.keys() & right.keys())
    print(f"Order {d} for {p} and {q}. Shared descendants: {common}.")
    assert common


if __name__ == "__main__":
    check_small_blocks()
    check_collision()
