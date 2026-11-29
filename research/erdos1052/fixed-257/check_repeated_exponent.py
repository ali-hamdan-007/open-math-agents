"""Exclusions for j=v2(e) on the fixed-257 unitary-perfect branch.
If e=2^j t with t odd and 257^(2^j)=-1 mod q, the odd prime q
divides 257^e+1 and hence n. Every q in the table is simple. Each
successive prime divides its predecessor plus one, so is forced into n.
An endpoint with its successor divisible by 3, 5, or 7 supplies that
prime a second time: the obligatory components 5, 19, 223 already pay
for them. An alternative terminal contradiction comes from a new p<477:
the six obligatory simple-prime abundancies and 1+1/p exceed two.
Run with Python 3. No factorization package or floating point is used.
"""
from fractions import Fraction
from math import isqrt, prod

rows = {
    5: [65537], 6: [769], 7: [7681, 23], 8: [25601], 9: [40961],
    11: [114689], 12: [319489], 13: [124665857], 14: [163841],
    15: [11272193], 16: [786433, 11], 17: [409993217],
    18: [26214401], 20: [715128833], 21: [10410262529],
    24: [2717908993, 281], 28: [66035122177, 613, 307]
}
required = (3, 5, 7, 19, 31, 223)
ratio = prod(Fraction(p + 1, p) for p in required)

def odd_prime(q):
    return q >= 3 and q % 2 == 1 and all(q % k for k in range(3, isqrt(q) + 1, 2))

for j, chain in rows.items():
    assert all(odd_prime(q) and q not in (*required, 257) for q in chain)
    assert pow(257, 1 << j, chain[0]) == chain[0] - 1
    assert all((p + 1) % q == 0 for p, q in zip(chain, chain[1:]))
    p = chain[-1]
    assert any((p + 1) % r == 0 for r in (3, 5, 7)) or ratio * (p + 1) >= 2 * p
assert all(j in rows for j in range(5, 10))
print(f"{len(rows)} impossible 2-adic valuations of e; 1024 divides e.")
