"""Recover candidate binary roots from an exact, already certified erased support.

This checks normalized predecessor compatibility. The optional Fermat-primality
test in the paper is separate. All arithmetic here is integer arithmetic.
"""
from math import gcd, isqrt, prod
from verify_window_model import SUPPORT, FORBIDDEN, verified_primes


def valuation(n, p):
    if n <= 0 or p < 2:
        raise ValueError("positive input and base at least two required")
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def trial_prime(n):
    if n % 2 == 0:
        return n == 2
    return n > 2 and all(n % d for d in range(3, isqrt(n) + 1, 2))


def support_data(vertices, isprime=trial_prime):
    T = set(vertices)
    if len(T) != len(vertices) or T & FORBIDDEN or not {5, 11, 19, 31} <= T:
        raise ValueError("inadmissible support")
    if any(p <= 3 or not isprime(p) for p in T):
        raise ValueError("ordinary prime vertices required")
    used = set()
    A = c = 0
    for p in T:
        a, b = valuation(p+1, 2), valuation(p+1, 3)
        A += a
        c += b
        remaining = (p+1) // (2**a * 3**b)
        for q in T:
            if remaining % q == 0:
                if q in used:
                    raise ValueError("multiple incoming suppliers")
                used.add(q)
                remaining //= q
        if remaining != 1:
            raise ValueError("ordinary factors not simple and closed")
    holes = sorted(T - used)
    H = prod(holes)
    assert prod(p+1 for p in T) * H == 2**A * 3**c * prod(T)
    return A, c, holes


def recover(vertices, isprime=trial_prime, min_index=60):
    A, c, holes = support_data(vertices, isprime)
    H = prod(holes)
    rows, solutions = [], []
    for d in (2, 3, 4):
        binary = A + 13 + d
        k = binary.bit_length() - 1
        if 2**k != binary:
            rows.append((d, binary, "not a power of two"))
            continue
        if k < min_index:
            rows.append((d, binary, "index below threshold"))
            continue
        a = binary - 1
        seed = 2**a + 1
        b = valuation(seed, 3)
        v = 8 - c - b
        if v < 2:
            rows.append((d, binary, "insufficient ternary valuation"))
            continue
        S = seed // 3**b
        B = gcd(S, H)
        Z = S // B
        Y = 2**d * 3**v * (H // B)
        total = Y - Z - 1
        discriminant = total**2 - 4*Z
        if total <= 0 or discriminant <= 0:
            rows.append((d, binary, "no distinct positive roots"))
            continue
        delta = isqrt(discriminant)
        if delta**2 != discriminant or (total - delta) % 2:
            rows.append((d, binary, "nonintegral roots"))
            continue
        z, w = (total-delta)//2, (total+delta)//2
        if not (2**55 <= z < w and z not in vertices and w not in vertices
                and z not in FORBIDDEN and w not in FORBIDDEN
                and all(p % 3 == 2 and p % 8 in (1, 3) and isprime(p) for p in (z, w))):
            rows.append((d, binary, "root hypotheses fail"))
            continue
        Q = set(vertices) | {z,w}
        assert seed % z == seed % w == 0
        assert seed*8192*prod(p+1 for p in Q) == 2**(a+1)*6561*prod(Q)
        solutions.append((k, a, z, w))
        rows.append((d, binary, "normalized completion"))
    return rows, solutions


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O")
    known = verified_primes()
    def prime_checked(n):
        return n in known or trial_prime(n)
    A, c, holes = support_data(SUPPORT, prime_checked)
    rows, solutions = recover(SUPPORT, prime_checked, min_index=1)
    print(f"A={A}, c={c}, holes={holes}")
    for d, binary, status in rows:
        print(f"d={d}: 2^k would have to be {binary} ({status})")
    assert A == 264 and c == 5 and not solutions
    assert [row[1] for row in rows] == [279,280,281]
    print("No index admits these erased vertices.")
