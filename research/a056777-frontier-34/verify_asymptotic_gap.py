"""Verify the polynomial identities and finite residue tables."""

from itertools import product
from math import gcd

import sympy


def cubic_coefficients(p, q):
    h = p * p + p + 1
    return (
        h * (q + 1) + 2 * p**3,
        2 * p**4 + 2 * p**3 * q + h * (q + 1) - 2,
        2 * p**4 * q + 24,
    )


def remainder(p, q, d):
    return (
        -(4 * d**2 + 6 * d) * p - 4 * d * p * q
        + 2 * d * q**2 + 4 * d**2 * q + 2 * d**3 + 4 * d - 24
    )


def check_identities():
    p, q, d = sympy.symbols("p q d")
    root_sum, pair_sum, root_product = cubic_coefficients(p, q)
    modulus = p**2 + p - 1

    def cubic(x):
        return 2 * x**3 - root_sum * x**2 + pair_sum * x - root_product

    assert sympy.expand(-cubic(q) - modulus * (q**3 - q) - 24) == 0
    assert sympy.expand(sympy.rem(cubic(q + d), modulus, p) - remainder(p, q, d)) == 0


def possible_k(modulus):
    even_modulus = modulus % 2 == 0
    units = [value for value in range(modulus) if gcd(value, modulus) == 1]
    parameters = (
        range(1, 2 * modulus, 2) if even_modulus else units
    )
    allowed = set()
    for p, q in product(parameters, repeat=2):
        if even_modulus and (p % 4 != 3 or q % 8 != 3):
            continue
        if modulus == 3 and p == q:
            continue
        if modulus == 25 and (p % 5 not in (2, 3) or q % 5 != 2):
            continue
        doubled = cubic_coefficients(p, q)
        if even_modulus:
            root_sum, pair_sum, root_product = (value // 2 for value in doubled)
        else:
            inverse_two = pow(2, -1, modulus)
            root_sum, pair_sum, root_product = (value * inverse_two for value in doubled)
        roots = {
            x for x in units
            if (((x - root_sum) * x + pair_sum) * x - root_product) % modulus == 0
        }
        for x, y in product(roots, repeat=2):
            z = (root_sum - x - y) % modulus
            if z not in roots:
                continue
            if (x * y + x * z + y * z - pair_sum) % modulus:
                continue
            if (x * y * z - root_product) % modulus:
                continue
            value = remainder(p, q, x - q)
            a = p * p + p - 1
            k_modulus = modulus // 2 if even_modulus else modulus
            allowed.update(k for k in range(k_modulus) if (value + 2 * a * k) % modulus == 0)
    return allowed


if __name__ == "__main__":
    check_identities()
    for p, q, d in product(range(3, 16, 4), range(3, 16, 8), range(0, 16, 2)):
        assert remainder(p, q, d) % 16 == 8
    expected = {
        3: {0, 1},
        7: {0, 1, 2, 3, 4, 5},
        25: {2, 3, 7, 8, 12, 13, 17, 18, 22, 23},
        32: {4},
    }
    for modulus, residues in expected.items():
        actual = possible_k(modulus)
        assert actual == residues
        print(f"cubic mod {modulus}: K residues {sorted(actual)}")
