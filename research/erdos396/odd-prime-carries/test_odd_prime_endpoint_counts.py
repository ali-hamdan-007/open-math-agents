"""Independent arithmetic verification of the odd-prime endpoint formulas."""

from fractions import Fraction
from math import comb
import unittest

from odd_prime_endpoint_counts import (
    excess_histogram,
    factorial_valuation,
    paid_count,
    paid_count_bounds,
    zero_carry_tail_count,
)


def integer_valuation(n: int, p: int) -> int:
    value = 0
    while n % p == 0:
        n //= p
        value += 1
    return value


class OddPrimeEndpointCountsTests(unittest.TestCase):
    def test_exact_histograms_by_factoring_integers(self):
        for p, b in ((3, 1), (3, 2), (3, 3), (3, 4), (5, 1), (5, 2), (5, 3)):
            size = p**b
            full = [[0] * (2 * b + 1) for _ in range(size)]
            exact = [[0] * (2 * b + 1) for _ in range(size)]
            for n in range(1, size):
                central_valuation = integer_valuation(comb(2 * n, n), p)
                factorial = 1
                falling = 1
                for h in range(1, n + 1):
                    factorial *= h
                    falling *= n + 1 - h
                    excess = (
                        b
                        - integer_valuation(factorial, p)
                        + integer_valuation(falling, p)
                        - central_valuation
                    )
                    full[h][excess] += 1
                    if n >= p ** (b - 1):
                        exact[h][excess] += 1
            for h in range(1, size):
                self.assertEqual(full[h], excess_histogram(p, h, b, 2 * b))
                self.assertEqual(
                    exact[h], excess_histogram(p, h, b, 2 * b, exact_digits=True)
                )

    def test_bounds_and_counts_by_cumulative_valuations(self):
        cases = ((3, 5), (3, 6), (5, 4), (7, 3), (11, 3), (13, 2), (101, 1))
        for p, b in cases:
            size = p**b
            factorials = [0]
            for n in range(1, 2 * size - 1):
                factorials.append(factorials[-1] + integer_valuation(n, p))
            central = [factorials[2 * n] - 2 * factorials[n] for n in range(size)]
            for h in range(1, size):
                all_count = 0
                exact_count = 0
                for n in range(h, size):
                    if factorials[n] - factorials[n - h] <= central[n]:
                        all_count += 1
                        exact_count += int(n >= p ** (b - 1))
                self.assertEqual(factorials[h], factorial_valuation(h, p))
                self.assertEqual(all_count, paid_count(p, h, b))
                self.assertEqual(exact_count, paid_count(p, h, b, exact_digits=True))
                bounds = paid_count_bounds(p, h, b)
                self.assertLessEqual(bounds.lower, exact_count)
                self.assertLessEqual(all_count, bounds.upper)
                if b == factorials[h]:
                    self.assertEqual(all_count, bounds.zero_excess)

    def test_closed_suffix_formula_by_enumeration(self):
        for p, longest in ((3, 7), (5, 6), (7, 5), (11, 4)):
            for length in range(longest + 1):
                powers = [p**j for j in range(1, length + 1)]
                counts = [0] * (length + 1)
                for suffix in range(p**length):
                    # A starting good state excludes the midpoint tie.
                    excess = sum(suffix % power > (power - 1) // 2 for power in powers)
                    counts[excess] += 1
                self.assertEqual(
                    counts,
                    [zero_carry_tail_count(p, length, s) for s in range(length + 1)],
                )

    def test_polynomial_tail_count_and_leading_coefficient(self):
        for p, h in ((3, 2), (3, 19), (5, 24), (7, 100), (101, 10200)):
            digits = []
            remaining = h
            while remaining:
                remaining, digit = divmod(remaining, p)
                digits.append(digit)
            q = (p + 1) // 2
            low_count = 1
            for j, digit in enumerate(digits):
                low_count *= min(p - digit, q - int(j == 0))
            for r in range(5):
                for exact_digits in (False, True):
                    values = [
                        Fraction(
                            sum(excess_histogram(
                                p, h, len(digits) + length, r,
                                exact_digits=exact_digits
                            )),
                            q**length,
                        )
                        for length in range(r + 1, 2 * r + 5)
                    ]
                    for _ in range(r):
                        values = [b - a for a, b in zip(values, values[1:])]
                    # The r-th difference is r! times the leading coefficient.
                    self.assertEqual(
                        values, [low_count * Fraction(q - 1, q) ** (2 * r)] * 4
                    )

    def test_empty_ranges(self):
        self.assertEqual([0, 0, 0], excess_histogram(3, 9, 2, 2))
        self.assertEqual(0, paid_count(3, 9, 2))
        self.assertEqual((0, 0, 0), paid_count_bounds(3, 9, 2))
        self.assertEqual(0, zero_carry_tail_count(3, 2, 3))


if __name__ == "__main__":
    unittest.main()
