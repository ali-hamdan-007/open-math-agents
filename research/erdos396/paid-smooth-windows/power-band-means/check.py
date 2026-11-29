from math import isqrt, log1p


def primes_through(x):
    sieve = bytearray(b"\x01") * (x + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, isqrt(x) + 1):
        if sieve[p]:
            sieve[p * p :: p] = b"\x00" * ((x - p * p) // p + 1)
    return (p for p in range(2, x + 1) if sieve[p])


def valuation(n, p):
    result = 0
    while n % p == 0:
        result += 1
        n //= p
    return result


def supply(n, p):
    result = 0
    power = p
    while power <= 2 * n:
        result += (2 * n) // power - 2 * (n // power)
        power *= p
    return result


def check_residue_formula():
    for p in (3, 5, 7, 11):
        for r in range(1, 5):
            for i in range((p - 1) // 2 + 1):
                observed = sum(
                    not supply(n, p) for n in range(i, p**r, p)
                )
                assert observed == ((p + 1) // 2) ** (r - 1)


def means(x, h, i, modulus, b):
    floor = x // 2
    start = floor + (b - floor) % modulus
    endpoint_count = len(range(start, x, modulus))
    counts = [0] * x.bit_length()
    for p in primes_through(x):
        power = p
        band = 1
        while power * p <= x:
            power *= p
            band += 1
        if modulus % p == 0:
            if start % p != i % p:
                continue
            first, step = start, modulus
        else:
            first = start + modulus * (((i - start) * pow(modulus, -1, p)) % p)
            step = modulus * p
        for n in range(first, x, step):
            if p > h:
                demand = valuation(n - i, p)
            else:
                demand = sum(valuation(n - j, p) for j in range(h))
            counts[band - 1] += demand > supply(n, p)
    return [count / endpoint_count for count in counts]


def check_band_enumerator():
    x, h, i, modulus, b = 128, 5, 3, 12, 7
    endpoints = [n for n in range(x // 2, x) if n % modulus == b]
    counts = [0] * x.bit_length()
    for n in endpoints:
        for p in primes_through(n - i):
            if (n - i) % p:
                continue
            demand = sum(valuation(n - j, p) for j in range(h))
            if demand <= supply(n, p):
                continue
            band = next(m for m in range(1, x.bit_length()) if p ** (m + 1) > x)
            counts[band - 1] += 1
    assert means(x, h, i, modulus, b) == [count / len(endpoints) for count in counts]


if __name__ == "__main__":
    check_residue_formula()
    check_band_enumerator()
    h, i, q, b = 5, 3, 12, 7
    target = [2 ** (1 - m) * log1p(1 / m) for m in range(1, 61)]
    print("Local digit-residue formula verified exhaustively for p=3,5,7,11 and r=1..4.")
    print(f"h={h}, i={i}, Q={q}, b={b}")
    print(f"{'X':>9} {'m=1':>10} {'m=2':>10} {'m=3':>10} {'m=4':>10} {'total':>10}")
    for x in (2**14, 2**17, 2**20, 2**23):
        observed = means(x, h, i, q, b)
        entries = [*observed[:4], sum(observed)]
        print(f"{x:>9} " + " ".join(f"{entry:10.6f}" for entry in entries))
    print("    limit " + " ".join(f"{entry:10.6f}" for entry in [*target[:4], sum(target)]))
