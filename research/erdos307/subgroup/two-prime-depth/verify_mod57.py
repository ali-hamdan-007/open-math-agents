"""Check the finite residue calculations for the obstruction modulo 57."""

from math import gcd


def verify():
    modulus = 57
    square_exponents = {pow(8, 2 * j, 19): j for j in range(3)}
    classes = []
    for residue in range(1, modulus):
        square = pow(residue, 2, 19)
        if gcd(residue, modulus) == 1 and square in square_exponents:
            if pow(residue, -1, 3) == square_exponents[square]:
                classes.append(residue)
    assert classes == [26, 46, 49, 50]

    root = 2
    assert len({pow(root, j, 19) for j in range(18)}) == 18
    assert pow(root, 6, 19) == pow(8, 2, 19)
    assert pow(root, 2, 19) ** 3 % 19 == pow(8, 2, 19)

    residue, size, period = 46, 68, 114
    for occupied in classes:
        assert pow(occupied, period, modulus) == 1
        assert period * pow(occupied, -1, modulus) % modulus == 0

    product = pow(residue, size, modulus)
    cofactors = size * pow(residue, size - 1, modulus) % modulus
    assert (product % 3, cofactors % 3) == (1, 2)
    assert (product % 19, cofactors % 19) == (7, 12)
    assert sum(pow(residue, 2 * k, modulus) for k in (6, size - 6)) % modulus == cofactors

    for prime, side_size in ((3, 4), (19, 18)):
        first, second = (pow(residue, k, prime) for k in (side_size, size - side_size))
        inverse = pow(residue, -1, prime)
        assert first * side_size * inverse % prime == second
        assert second * (size - side_size) * inverse % prime == first
        assert first**2 % prime == pow(residue, 12, prime)
        assert side_size % 2 == 0
        assert min(side_size, size - side_size) >= 3

    roots = {x for x in range(19) if (x * x - cofactors * x + product**2) % 19 == 0}
    assert roots == {1, 11}
    assert {square_exponents[x] for x in roots} == {0, 2}
    assert all(pow(r, 2, 3) == 1 for r in classes)
    print("Verified the modulo-57 obstruction and its local witnesses.")


if __name__ == "__main__":
    verify()
