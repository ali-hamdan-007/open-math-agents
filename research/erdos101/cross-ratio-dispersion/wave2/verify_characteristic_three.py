#!/usr/bin/env python3
"""Audit the t=2 characteristic-three example in the actual affine plane."""
from collections import defaultdict
from itertools import combinations

Q = 81
BASE = 9
DIGITS = [tuple(number // 3**index % 3 for index in range(4)) for number in range(Q)]


def label(digits):
    return sum(digit * 3**index for index, digit in enumerate(digits))


def add(left, right):
    return label((a + b) % 3 for a, b in zip(DIGITS[left], DIGITS[right]))


def neg(value):
    return label((-digit) % 3 for digit in DIGITS[value])


def sub(left, right):
    return add(left, neg(right))


def mul(left, right):
    # Reduce modulo X^4 + X + 2 over F_3.
    coefficients = [0] * 7
    for i, a in enumerate(DIGITS[left]):
        for j, b in enumerate(DIGITS[right]):
            coefficients[i + j] += a * b
    for i in range(6, 3, -1):
        coefficients[i - 4] -= 2 * coefficients[i]
        coefficients[i - 3] -= coefficients[i]
    return label(coefficient % 3 for coefficient in coefficients[:4])


def power(value, exponent):
    result = 1
    for _ in range(exponent):
        result = mul(result, value)
    return result


INVERSE = [0] + [power(value, Q - 2) for value in range(1, Q)]


def line(left, right):
    x, y = left
    u, v = right
    slope = mul(sub(y, v), INVERSE[sub(x, u)])
    return slope, sub(y, mul(slope, x))


def incident(point, carrier):
    x, y = point
    slope, intercept = carrier
    return y == add(mul(slope, x), intercept)


def witnesses(parameter):
    v, u = divmod(parameter, BASE)
    return (neg(u), BASE * neg(v)), (sub(v, u), (BASE + 1) * neg(v))


def main():
    assert all(mul(value, INVERSE[value]) == 1 for value in range(1, Q))
    cloud = [(value, power(value, 3)) for value in range(Q)]
    anchors = {
        label_value
        for index in range(BASE)
        for label_value in (index, BASE * index, (BASE + 1) * index)
    }
    carriers = defaultdict(set)
    for left, right in combinations(range(Q), 2):
        carriers[line(cloud[left], cloud[right])].update((left, right))
    assert len(carriers) == Q * (Q - 1) // 6
    assert all(len(parameters) == 3 for parameters in carriers.values())

    good = 0
    witness_marks = set()
    for parameters in carriers.values():
        if not parameters.isdisjoint(anchors):
            continue
        all_anchors = [anchor for p in parameters for pair in witnesses(p) for anchor in pair]
        if len(set(all_anchors)) != 12:
            continue
        good += 1
        for parameter in parameters:
            witness_marks.add(parameter)
            first, second = witnesses(parameter)
            assert set(first + second) <= anchors
            first_secant = line(*(cloud[index] for index in first))
            second_secant = line(*(cloud[index] for index in second))
            assert first_secant != second_secant
            assert incident(cloud[parameter], first_secant)
            assert incident(cloud[parameter], second_secant)
    assert good == (BASE - 1) * (BASE - 3) * (BASE - 6) * (BASE - 8) // 6
    print(f"{Q} points, {len(anchors)} anchors, {len(carriers)} three-point lines.")
    print(f"{good} admissible carriers, using {len(witness_marks)} distinct marks.")


if __name__ == "__main__":
    main()
