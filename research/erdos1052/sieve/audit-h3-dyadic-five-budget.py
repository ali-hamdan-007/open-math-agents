"""Exact rational replay of the two H3 abundance estimates using integer products."""

from math import isqrt


def trial_primes(limit):
    return [2] + [n for n in range(3, limit + 1, 2)
                  if all(n % d for d in range(3, isqrt(n) + 1, 2))]


def product_tree(values):
    nodes = list(values)
    while len(nodes) > 1:
        carry = nodes[-1:] if len(nodes) % 2 else []
        nodes = [a*b for a, b in zip(nodes[::2], nodes[1::2])] + carry
    return nodes[0] if nodes else 1


def valuation(n, p):
    count = 0
    while n % p == 0:
        n //= p
        count += 1
    return count


def ceiling12(numerator, denominator):
    return -(-10**12 * numerator // denominator)


def exact_case(base, primes, low):
    m = 45_000
    factors = [base, ((m + 1)**2456, m**2456)]
    if low:
        factors.append((201**4, 200**4))
    else:
        factors.append((5**6 + 1, 5**6 + 5**4))
    active = 0
    for q in primes:
        if q < 13 or q >= m or q % 3 != 1:
            continue
        c = valuation(q + 1, 2)
        d = valuation(q + 1, 5) if low else 0
        num = q * (q + 1) * m**c * 200**d
        den = (q*q + 1) * (m + 1)**c * 201**d
        if num > den:
            factors.append((num, den))
            active += 1
    numerator = product_tree(num for num, _ in factors)
    denominator = product_tree(den for _, den in factors)
    assert numerator < 2 * denominator
    return active, ceiling12(numerator, denominator)


if __name__ == "__main__":
    cutoff = 100_000
    primes = trial_primes(cutoff)
    assert len(primes) == 9592 and primes[-1] == 99991
    odd = [p for p in primes if p >= 5]
    baseline = ((cutoff + 1) * (2**488 + 1) * product_tree(p*p + 1 for p in odd),
                cutoff * 2**488 * product_tree(p*p for p in odd))
    print(f"baseline upper {ceiling12(*baseline)}/10^12")
    for low, label in ((True, "e5 <= 4"), (False, "e5 >= 6")):
        count, upper = exact_case(baseline, primes, low)
        print(f"{label}: {count} active factors, upper {upper}/10^12")

