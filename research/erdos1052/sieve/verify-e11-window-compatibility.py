"""Check the dyadic obstruction and exact rational bounds for the 37-member support."""
from fractions import Fraction
from math import prod

from verify_window_model import SUPPORT, TARGET, verify


def v2(n):
    return (n & -n).bit_length() - 1


def verify_obstruction():
    verify()
    vertices = set(SUPPORT)
    roots = sorted(q for q in vertices if all((p + 1) % q for p in vertices))
    abundance = prod((Fraction(p + 1, p) for p in vertices), start=Fraction(1))
    gap = TARGET - abundance
    assert abundance.denominator == prod(roots)
    assert all(q % 8 in {5, 7} for q in roots)
    assert 0 < gap < Fraction(1, 2**55)

    dyadic_units = sum(v2(p + 1) for p in vertices)
    possible_powers = [13 + dyadic_units + d for d in (2, 3, 4)]
    assert possible_powers == [279, 280, 281]
    assert all(x & (x - 1) for x in possible_powers)
    print("sum v2(p+1) =", dyadic_units)
    print("candidate values for 2^k =", possible_powers)
    print("all excluded by the power-of-two test")

    assert 8 / gap < 2**60
    assert abundance.denominator < 2**272
    print("unsupplied roots =", roots)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    verify_obstruction()
