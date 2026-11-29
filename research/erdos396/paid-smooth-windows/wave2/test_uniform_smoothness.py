import math
import unittest
from fractions import Fraction


def primes_through(limit):
    return [
        n for n in range(2, limit + 1)
        if all(n % d for d in range(2, math.isqrt(n) + 1))
    ]


def partition(h, y):
    moduli = [1] * h
    ratios = [Fraction(1)] * h
    for p in primes_through(y):
        j = max(range(h), key=ratios.__getitem__)
        moduli[j] *= p
        ratios[j] *= Fraction(p - 1, p)
        assert max(ratios) <= 2 * min(ratios)
    return moduli, ratios


def valuation(n, p):
    count = 0
    while n % p == 0:
        n //= p
        count += 1
    return count


def factorial_valuation(n, p):
    count = 0
    while n:
        n //= p
        count += n
    return count


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def cyclotomic_values(a, exponents):
    values = {}
    for d in exponents:
        proper = math.prod(val for e, val in values.items() if d % e == 0)
        values[d], remainder = divmod(a ** d - 1, proper)
        assert remainder == 0
    return values


class UniformSmoothnessTests(unittest.TestCase):
    def test_greedy_partition_exact_ratios(self):
        for h in (1, 2, 4, 12):
            for y in (3, 11, 100, 1000):
                ds, ratios = partition(h, y)
                primes = primes_through(y)
                self.assertEqual(math.prod(ds), math.prod(primes))
                self.assertEqual(
                    math.prod(ratios),
                    math.prod(Fraction(p - 1, p) for p in primes),
                )
                for d, ratio in zip(ds, ratios):
                    self.assertEqual(
                        ratio, math.prod(Fraction(p - 1, p) for p in primes if d % p == 0),
                    )

    def test_effective_bounds_on_small_crt_examples(self):
        for h in range(1, 5):
            ds, ratios = partition(h, 7)
            D = math.prod(ds)
            for R in (11, 17):
                exponents = {}
                shifts = {}
                for q in primes_through(R):
                    if q > h:
                        exponents[q] = D
                        continue
                    shifts[q] = 1 + max(
                        max(s for s in range(h + 1) if q ** s <= h),
                        factorial_valuation(h, q),
                    )
                    exponents[q] = next(
                        e for e in range(shifts[q], shifts[q] + D)
                        if all((e - valuation(j, q)) % d == 0
                               for j, d in enumerate(ds, 1))
                    )
                M = math.prod(q ** e for q, e in exponents.items())
                n = M - 1
                lower = math.prod(q ** D for q in exponents if q > h)
                upper = math.prod(q ** (D + shifts.get(q, 0)) for q in exponents)
                self.assertLessEqual(lower, M)
                self.assertLessEqual(M, upper)
                factor_log_bound = (
                    float(max(ratios)) * math.log(M)
                    + D * math.exp(-(math.log(M) - math.log(h)) / D)
                )
                for j, d_j in enumerate(ds, 1):
                    a = math.prod(
                        q ** ((e - valuation(j, q)) // d_j)
                        for q, e in exponents.items()
                    )
                    self.assertEqual(M, j * a ** d_j)
                    values = cyclotomic_values(a, divisors(d_j))
                    self.assertEqual(M - j, j * math.prod(values.values()))
                    for d, value in values.items():
                        degree = sum(math.gcd(i, d) == 1 for i in range(1, d + 1))
                        self.assertLessEqual(value, (a + 1) ** degree)
                        self.assertLessEqual(math.log(value), factor_log_bound + 1e-10)
                for q, e in exponents.items():
                    supply = factorial_valuation(2 * n, q) - 2 * factorial_valuation(n, q)
                    demand = sum(valuation(M - j, q) for j in range(1, h + 1))
                    self.assertEqual(demand, factorial_valuation(h, q))
                    self.assertGreaterEqual(supply, e)
                    self.assertGreaterEqual(supply, demand)


if __name__ == "__main__":
    unittest.main()
