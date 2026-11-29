import math
import unittest


def primes_through(limit):
    return [
        n for n in range(2, limit + 1)
        if all(n % d for d in range(2, math.isqrt(n) + 1))
    ]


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


class LargePrimeSplitTests(unittest.TestCase):
    def test_cofactor_and_cube_band(self):
        primes = primes_through(300)
        covered_cases = set()
        for h in range(1, 12):
            for n in range(h, 301):
                for p in primes:
                    if p <= 2 * (h - 1) or n % p >= h:
                        continue
                    a = n // p
                    if not a:
                        continue
                    supply = valuation(math.comb(2 * n, n), p)
                    demand = valuation(math.prod(range(n - h + 1, n + 1)), p)
                    self.assertEqual(supply, valuation(math.comb(2 * a, a), p))
                    self.assertEqual(demand, 1 + valuation(a, p))
                    if p * p > 2 * n:
                        self.assertEqual(supply, 0)
                        covered_cases.add("square-root obstruction")
                    elif p ** 3 > 2 * n:
                        self.assertEqual(demand <= supply, 2 * (a % p) >= p)
                        covered_cases.add(demand <= supply)
        self.assertEqual(covered_cases, {"square-root obstruction", True, False})

    def test_crt_window_and_low_rows(self):
        for ds in [(3,), (3, 5), (3, 5, 7), (3, 5, 7, 11)]:
            h = len(ds)
            self.assertEqual(len(set(ds)), h)
            D = math.prod(ds)
            for R in (7, 11, 19):
                exponents = {}
                for q in primes_through(R):
                    if q > h:
                        exponents[q] = D
                        continue
                    exponents[q] = next(
                        e for e in range(1, 2 * D + 1)
                        if q ** e > h and e >= factorial_valuation(h, q)
                        and all((e - valuation(j, q)) % d == 0
                                for j, d in enumerate(ds, 1))
                    )
                M = math.prod(q ** e for q, e in exponents.items())
                n = M - 1
                for j, d in enumerate(ds, 1):
                    A = math.prod(
                        q ** ((e - valuation(j, q)) // d)
                        for q, e in exponents.items()
                    )
                    self.assertEqual(M, j * A ** d)
                    self.assertEqual(M - j, j * (A - 1) * sum(A ** k for k in range(d)))
                for q, e in exponents.items():
                    supply = factorial_valuation(2 * n, q) - 2 * factorial_valuation(n, q)
                    demand = sum(valuation(M - j, q) for j in range(1, h + 1))
                    self.assertEqual(demand, factorial_valuation(h, q))
                    self.assertGreaterEqual(supply, e)
                    self.assertGreaterEqual(supply, demand)

    def test_exact_progression_count(self):
        b, u, h = 19, 5, 9
        X = 2 ** b
        M = 2 ** (b - u - 1)
        primes = [p for p in primes_through(M) if p * p > 2 * X]
        for i in range(h):
            enumerated = sum(
                any((2 ** u * t - 1 - i) % p == 0 for p in primes)
                for t in range(M + 1, 2 * M + 1)
            )
            counted = 0
            for p in primes:
                residue = (1 + i) * pow(2 ** u, -1, p) % p
                counted += (2 * M - residue) // p - (M - residue) // p
            self.assertEqual(enumerated, counted)


if __name__ == "__main__":
    unittest.main()
