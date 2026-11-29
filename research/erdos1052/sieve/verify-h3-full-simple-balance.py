"""Exact finite checks for the adaptive H3 simple-balance countermodel."""

from contextlib import redirect_stdout
from fractions import Fraction
from io import StringIO
from re import fullmatch

from analytic_h3_abundant_sieve import certificate
from h3_upper_route_obstruction import prime


def ceil_fraction(value, places):
    scale = 10**places
    return -(-value.numerator * scale // value.denominator)


def core_bounds():
    report = StringIO()
    with redirect_stdout(report):
        certificate()
    count_line, bound_line, parity_line = report.getvalue().splitlines()
    summary = fullmatch(r"count=(\d+) last=(\d+) dyadic_cost=(\d+)", count_line)
    certificate_values = fullmatch(r"product_lower_bound=(\d+)/(\d+) > 2", bound_line)
    count, largest, dyadic_cost = map(int, summary.groups())
    floor_register, scale = map(int, certificate_values.groups())
    assert (count, largest, dyadic_cost) == (196_651, 11_275_609, 384_682)
    assert (floor_register, scale) == (2_305_843_110_707_114_378, 2**60)
    assert parity_line == "cost_minus_count_odd=True" and (dyadic_cost - count) % 2 == 1

    lower = Fraction(floor_register, scale)
    upper = Fraction(floor_register, scale - count)
    assert 2 < lower < upper < 3
    # The original greedy routine takes 13 and 19 before any possible stop.
    assert prime(13) and prime(19) and 2*13 - 1 > 19
    assert Fraction(14, 13) < 2 and 19 + 1 == 4*5
    print("core simple primes", count, "dyadic cost", dyadic_cost, "largest", largest)
    print("core abundance lies between", ceil_fraction(lower, 14) - 1,
          "and", ceil_fraction(upper, 14), "over 10^14")


def gap_threshold():
    # a >= 488 gives the weaker, hand-checkable bound used here.
    assert Fraction(1, 2**9) + Fraction(7, 50) < Fraction(1, 7)
    assert Fraction(14, Fraction(7, 6)) == 12
    assert 12**6 == 2_985_984
    print("external-defect simple-prime lower bound", 12**6)


def original_model_first_simple_failure():
    q = 13
    parents = []
    contribution = 0
    for p in range(13, 60_794, 6):
        if (p + 1) % q != 0 or (p + 1) % 257 == 0 or not prime(p):
            continue
        parents.append(p)
        remainder = p + 1
        while remainder % q == 0:
            contribution += 1
            remainder //= q
    assert parents[:3] == [103, 181, 337]
    assert len(parents) == 244 and contribution == 266
    print("original model q=13 sources", len(parents), "valuation", contribution)


if __name__ == "__main__":
    core_bounds()
    gap_threshold()
    original_model_first_simple_failure()
