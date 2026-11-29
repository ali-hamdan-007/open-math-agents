"""Enumerate the two linear-factor criteria over a small box of parameters."""

from math import isqrt

from check_linear_factors import carry_levels, factorial_valuation, valuation


def primes_up_to(bound):
    return [
        p for p in range(2, bound + 1)
        if all(p % divisor for divisor in range(2, isqrt(p) + 1))
    ]


def check_range():
    counts = {"predecessor": 0, "successor": 0}
    for p in primes_up_to(199):
        for a in range(1, 4):
            for c in range(1, 5):
                for d in range(1, 7):
                    for h in range(1, 6):
                        for j in range(1, h + 1):
                            for name, base, eligible in [
                                ("predecessor", c * p**a + 1, p > 2 * j * (1 + c)**d),
                                ("successor", c * p**a - 1, d % 2 == 0 and p > max(2 * h, 2 * j * d * c)),
                            ]:
                                if not eligible:
                                    continue
                                n = j * base**d - 1
                                demand = sum(valuation(n - i, p) for i in range(h))
                                supply = factorial_valuation(2 * n, p) - 2 * factorial_valuation(n, p)
                                levels = carry_levels(n, p)
                                assert supply == len(levels)
                                if name == "predecessor":
                                    assert demand >= a and supply == 0
                                else:
                                    assert demand == a and set(range(a + 1, 2 * a + 1)) <= set(levels)
                                counts[name] += 1
    return counts


if __name__ == "__main__":
    print(check_range())
