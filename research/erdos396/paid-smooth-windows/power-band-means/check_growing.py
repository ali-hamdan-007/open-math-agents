from math import gcd

from check import primes_through


def check_reverse_count(x, q, b, i, primes):
    endpoints = [n for n in range(x // 2, x) if n % q == b]
    t = len(endpoints)
    eligible = [p for p in primes if p > t and gcd(p, q) == 1]
    direct = {(n, p) for n in endpoints for p in eligible if (n - i) % p == 0}
    d = gcd(b - i, q)
    reduced_modulus = q // d
    reverse = set()
    for j in range(1, (x - 1) // (d * (t + 1)) + 1):
        if gcd(j, reduced_modulus) != 1:
            continue
        for p in eligible:
            if (j * p - (b - i) // d) % reduced_modulus:
                continue
            n = i + d * j * p
            if x // 2 <= n < x:
                reverse.add((n, p))
    assert reverse == direct


if __name__ == "__main__":
    x = 384
    primes = list(primes_through(x))
    for q in range(1, 33):
        for b in range(q):
            for i in range(4):
                check_reverse_count(x, q, b, i, primes)
    print("Reverse prime/cofactor enumeration verified for 2,112 modulus-residue-offset triples.")
