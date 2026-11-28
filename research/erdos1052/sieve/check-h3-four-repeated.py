"""Exact rational certificates for excluding four repeated odd primes in H3."""

from fractions import Fraction as F
from math import factorial, isqrt, prod


def main():
    base = F(55, 72) + F(5, 1024)

    def geometric(w, u):
        return base * F(w, w - 1) * F(u, u - 1)

    def parity(u):
        return F(7, 6) * (
            (F(55, 72) + F(35, 72 * u)) / (1 - F(1, u**2))
            + F(5, 1024) * F(u, u - 1)
        )

    cases = [
        ("w at least 11", geometric(11, 13), [50]),
        ("w=7 and u at least 23", geometric(7, 23), [50, 56]),
        ("w=7 and u=13", geometric(7, 13), [50, 56, 14]),
        ("w=7 and u=19", geometric(7, 19), [50, 56, 20]),
        ("w=7 and u=17", parity(17), [50, 56]),
        ("w=7 and u=11", parity(11), [50, 56, 176, 320, 392, 512, 560, 686]),
    ]
    for name, raw_mass, excluded in cases:
        for h in excluded:
            assert h % 3 == 2
            if h == 14:
                assert name == "w=7 and u=13"
            elif h == 20:
                assert name == "w=7 and u=19"
            else:
                assert any((h - 1) % d == 0 for d in range(2, isqrt(h - 1) + 1))
        bound = raw_mass - F(5, 8) - sum(F(1, h) for h in excluded)
        assert bound < F(39, 140)
        print(f"{name}: T <= {bound}")

    assert F(39, 140) * F(14, 13) * F(25, 12) == F(5, 8)
    x = F(5, 8)
    exp_bound = sum(x**j / factorial(j) for j in range(5)) + x**5 / factorial(5) / (1 - x / 6)
    other_components = prod(
        [1 + F(1, 2**16), F(26, 25), F(50, 49), F(122, 121), 1 + F(1, 257**2)]
    )
    assert exp_bound * other_components < 2
    print(f"All four-repeated-prime cases have abundancy below {exp_bound * other_components} < 2.")


if __name__ == "__main__":
    main()
