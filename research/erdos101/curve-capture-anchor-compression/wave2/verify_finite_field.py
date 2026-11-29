import argparse
from collections import Counter
from itertools import combinations, combinations_with_replacement


def remainder(polynomial, divisor):
    while polynomial.bit_length() >= divisor.bit_length():
        polynomial ^= divisor << (polynomial.bit_length() - divisor.bit_length())
    return polynomial


def gcd(left, right):
    while right:
        left, right = right, remainder(left, right)
    return left


class BinaryField:
    def __init__(self, degree, modulus):
        self.order = 1 << degree
        self.modulus = modulus

    def multiply(self, left, right):
        product = 0
        while right:
            if right & 1:
                product ^= left
            right >>= 1
            left <<= 1
            if left & self.order:
                left ^= self.modulus
        return product

    def power(self, value, exponent):
        result = 1
        while exponent:
            if exponent & 1:
                result = self.multiply(result, value)
            value = self.multiply(value, value)
            exponent >>= 1
        return result


def build_field(degree):
    indeterminate = 2
    for modulus in range((1 << degree) + 1, 1 << (degree + 1), 2):
        candidate = BinaryField(degree, modulus)
        frobenius = indeterminate
        # A reducible polynomial has an irreducible factor of degree at
        # most degree // 2. A factor of degree j divides X^(2^j) - X.
        for j in range(1, degree // 2 + 1):
            frobenius = candidate.multiply(frobenius, frobenius)
            if gcd(frobenius ^ indeterminate, modulus) != 1:
                break
        else:
            return candidate
    raise AssertionError("no irreducible polynomial found")


def coordinates_over_f4(field, scalars, dimension):
    coordinates = {0: ()}
    for _ in range(dimension):
        basis_element = next(a for a in range(field.order) if a not in coordinates)
        coordinates = {
            value ^ field.multiply(basis_element, scalar): coordinates[value] + (scalar,)
            for value in coordinates
            for scalar in scalars
        }
    assert len(coordinates) == field.order
    return coordinates, {vector: value for value, vector in coordinates.items()}


def verify_all_secants(field, frobenius):
    slopes = {
        delta: field.multiply(frobenius[delta], field.power(delta, field.order - 2))
        for delta in range(1, field.order)
    }
    secants = Counter()
    for left, right in combinations(range(field.order), 2):
        slope = slopes[left ^ right]
        intercept = frobenius[left] ^ field.multiply(slope, left)
        secants[slope, intercept] += 1
    assert set(secants.values()) == {6}
    assert len(secants) == field.order * (field.order - 1) // 12
    return len(secants)


def verify(t):
    assert t >= 2 and t % 2 == 0
    field = build_field(4 * t)
    q = field.order
    k = 4 ** (t - 1)
    square = lambda x: field.multiply(x, x)
    omega = next(a for a in range(2, q) if square(a) ^ a ^ 1 == 0)
    omega2 = square(omega)
    scalars = (0, 1, omega, omega2)
    frobenius = [field.power(a, k) for a in range(q)]
    assert {a for a in range(q) if frobenius[a] == a} == set(scalars)

    coordinates, values = coordinates_over_f4(field, scalars, 2 * t)
    zeros = (0,) * t
    left_part = {a: values[vector[:t] + zeros] for a, vector in coordinates.items()}
    right_part = {a: a ^ left_part[a] for a in coordinates}
    anchors = set(left_part.values()) | set(right_part.values())
    assert len(anchors) == 2 * 4**t - 1
    assert len(anchors) ** 2 < 4 * q

    scale_omega = [field.multiply(omega, a) for a in range(q)]
    scale_omega2 = [field.multiply(omega2, a) for a in range(q)]

    def witnesses(x):
        u, v = left_part[x], right_part[x]
        return scale_omega[u], scale_omega2[u], scale_omega[v], scale_omega2[v]

    def on_join(point, left, right):
        if left == right:
            return point == left
        left_side = field.multiply(point ^ left, frobenius[right] ^ frobenius[left])
        right_side = field.multiply(right ^ left, frobenius[point] ^ frobenius[left])
        return left_side == right_side

    anchor_uses = Counter()
    for x in set(coordinates) - anchors:
        a, b, c, d = witnesses(x)
        assert {a, b, c, d} <= anchors and len({a, b, c, d}) == 4
        assert on_join(x, a, d) and on_join(x, b, c)
        assert not on_join(b, a, d)
        anchor_uses.update((a, b, c, d))
    assert set(anchor_uses) == anchors - {0}
    assert set(anchor_uses.values()) == {2 * (4**t - 1)}

    core = {
        x for x, vector in coordinates.items()
        if vector[0] == vector[t] == 1 and vector[1] == vector[t + 1]
    }
    directions = {
        x for x, vector in coordinates.items()
        if vector[0] == vector[t] == 0 and vector[1] == vector[t + 1] == 1
    }
    assert len(core) == q // 64
    assert len(directions) == q // 256
    assert core.isdisjoint(anchors)

    colors = {}
    for anchor in anchors - {0}:
        vector = coordinates[anchor]
        offset = 0 if left_part[anchor] else t
        alpha, beta = vector[offset : offset + 2]
        if alpha in (omega, omega2):
            role = field.multiply(beta, field.power(alpha, 2))
            colors[anchor] = role, (0 if offset == 0 else 2) + (alpha == omega2)
    for point in core:
        role = coordinates[point][1]
        assert [colors[a] for a in witnesses(point)] == [(role, j) for j in range(4)]

    role_zero = sorted(point for point in core if coordinates[point][1] == 0)
    degree = Counter()
    line_count = 0
    checked_lines = 0
    stride = max(1, (q * q // 65536) // 128)
    for point in role_zero:
        for direction in sorted(directions):
            line = (
                point, point ^ direction, point ^ scale_omega[direction],
                point ^ scale_omega2[direction],
            )
            assert len(set(line)) == 4
            assert all(x in core for x in line)
            assert tuple(coordinates[x][1] for x in line) == scalars
            if line_count % stride == 0:
                assert all(on_join(x, line[0], line[1]) for x in line)
                for left in line:
                    for right in set(line) - {left}:
                        for a, b in combinations_with_replacement(witnesses(left), 2):
                            assert all(not on_join(z, a, b) for z in witnesses(right))
                checked_lines += 1
            degree.update(line)
            line_count += 1

    # Each enumerated line has exactly one role-zero point, and its
    # direction is represented by exactly one vector of role increment 1.
    assert set(degree) == core and set(degree.values()) == {q // 256}
    s = 65536
    assert line_count == q * q // s
    assert 2 * q <= s * len(core) and 2 * q * q <= 3 * s * line_count
    assert all(q <= s * value for value in degree.values())
    energy = sum(value**2 for value in degree.values())
    assert s * s * energy == 1024 * q**3

    trial_degree = min(8, k - 1)
    exponents = [i + k * j for i in range(trial_degree + 1) for j in range(trial_degree - i + 1)]
    assert len(set(exponents)) == len(exponents) and max(exponents) == trial_degree * k
    secant_check = f", all {verify_all_secants(field, frobenius):,} secants checked" if t == 2 else ""
    print(
        f"t={t} q={q:,} Frobenius exponent={k} modulus={field.modulus:#x} "
        f"anchors={len(anchors):,} core={len(core):,} G={line_count:,} "
        f"degree={q // 256:,} separation checks={checked_lines:,}{secant_check}"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Verify the finite-field curve-capture obstruction")
    parser.add_argument("t", type=int, nargs="*", choices=(2, 4), default=None)
    for value in parser.parse_args().t or [2, 4]:
        verify(value)
