import itertools
import math
import unittest
from fractions import Fraction


def primes_through(limit):
    return [
        n for n in range(2, limit + 1)
        if all(n % d for d in range(2, math.isqrt(n) + 1))
    ]


def valuation(n, p):
    exponent = 0
    while n % p == 0:
        n //= p
        exponent += 1
    return exponent


def factorial_valuation(n, p):
    exponent = 0
    while n:
        n //= p
        exponent += n
    return exponent


class SievedSmoothWindowTests(unittest.TestCase):
    def test_finite_sieve_and_surviving_endpoint(self):
        # d_1=1, d_2=3. The least e_2 >= 2 with e_2 ≡ 1 (mod 3) is 4.
        h, D, M0, T, z = 2, 3, 16, 5000, 173
        U = (2 * h * D) ** 2
        primes = primes_through(z)
        Q = math.prod(p for p in primes if p <= U)
        root_sets = {}
        for p in primes:
            if p <= U:
                continue
            scale = M0 * pow(Q, D, p) % p
            self.assertNotEqual(scale, 0)
            roots = {t for t in range(p) if 1 <= scale * pow(t, D, p) % p <= h}
            self.assertNotIn(0, roots)
            self.assertLessEqual(len(roots), h * math.gcd(D, p - 1))
            root_sets[p] = roots

        survivors = [
            t for t in range(T, 2 * T)
            if all(t % p not in roots for p, roots in root_sets.items())
        ]
        self.assertGreater(len(survivors), 0)

        for order in (1, 3):
            exact = 0
            main = Fraction(0)
            error = 0
            for k in range(order + 1):
                for subset in itertools.combinations(root_sets, k):
                    modulus = math.prod(subset)
                    r_count = math.prod(len(root_sets[p]) for p in subset)
                    classes = []
                    for remainders in itertools.product(*(root_sets[p] for p in subset)):
                        residue = sum(
                            r * (modulus // p) * pow(modulus // p, -1, p)
                            for r, p in zip(remainders, subset)
                        ) % modulus
                        classes.append(residue)
                    self.assertEqual(len(set(classes)), r_count)
                    intersections = sum(
                        (2 * T - 1 - r) // modulus - (T - 1 - r) // modulus
                        for r in classes
                    )
                    signed = (-1) ** k
                    exact += signed * intersections
                    main += signed * Fraction(T * r_count, modulus)
                    error += r_count
            self.assertLessEqual(exact, len(survivors))
            self.assertLessEqual(abs(exact - main), error)

        k = Q * survivors[0]
        M = M0 * k ** D
        n = M - 1
        self.assertEqual(M // 2, (2 * k) ** 3)
        self.assertEqual(M - 2, 2 * (2 * k - 1) * ((2 * k) ** 2 + 2 * k + 1))
        for p in primes:
            demand = valuation(n, p) + valuation(n - 1, p)
            supply = factorial_valuation(2 * n, p) - 2 * factorial_valuation(n, p)
            if p > U:
                self.assertEqual(demand, 0)
            self.assertLessEqual(demand, supply)


if __name__ == "__main__":
    unittest.main()
