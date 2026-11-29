"""Exact check of classical reflected Singer repairs for a bounded range of q.

Usage: python check.py [--minimum 2] [--maximum 64] [--all-shifts]
All arithmetic, including cyclic convolution, uses Python integers.
"""
from argparse import ArgumentParser
from itertools import product
from math import comb, isqrt


def prime_powers(minimum, maximum):
    orders = []
    for prime in range(2, maximum + 1):
        if any(prime % divisor == 0 for divisor in range(2, isqrt(prime) + 1)):
            continue
        power, order = 1, prime
        while order <= maximum:
            if order >= minimum:
                orders.append((order, prime, power))
            power += 1
            order *= prime
    return sorted(orders)


def prime_divisors(number):
    prime = 2
    while prime * prime <= number:
        if number % prime == 0:
            yield prime
            while number % prime == 0:
                number //= prime
        prime += 1
    if number > 1:
        yield number


def singer(order, prime, power):
    degree = 3 * power
    field_order = order**3
    modulus = order * order + order + 1
    unit_order = field_order - 1
    one = (1,) + (0,) * (degree - 1)
    generator = (0, 1) + (0,) * (degree - 2)
    proper_indices = tuple(unit_order // d for d in prime_divisors(unit_order))

    def multiply(left, right):
        result = [0] * (2 * degree - 1)
        for i, x in enumerate(left):
            for j, y in enumerate(right):
                result[i + j] += x * y
        for k in range(len(result) - 1, degree - 1, -1):
            leading = result[k] % prime
            if leading:
                for i, c in enumerate(coefficients):
                    result[k - degree + i] -= leading * c
        return tuple(c % prime for c in result[:degree])

    def exponentiate(element, exponent):
        result = one
        while exponent:
            if exponent & 1:
                result = multiply(result, element)
            exponent >>= 1
            if exponent:
                element = multiply(element, element)
        return result

    for coefficients in product(range(prime), repeat=degree):
        if not coefficients[0]:
            continue
        if exponentiate(generator, unit_order) != one:
            continue
        if all(exponentiate(generator, i) != one for i in proper_indices):
            break
    else:
        raise AssertionError("No primitive polynomial found")

    steps = generator, exponentiate(generator, order), exponentiate(generator, order**2)
    values = (one,) * 3
    anchors = set()
    for exponent in range(modulus):
        if all(sum(column) % prime == 0 for column in zip(*values)):
            anchors.add(exponent)
        values = tuple(multiply(value, step) for value, step in zip(values, steps))
    assert len(anchors) == order + 1
    assert len({(x - y) % modulus for x in anchors for y in anchors if x != y}) == modulus - 1
    assert {(prime * x) % modulus for x in anchors} == anchors
    return anchors, coefficients


def cyclic_convolution(left, right, modulus):
    """Convolve two indicator sets using a radix greater than any coefficient."""
    if not left or not right:
        return [0] * modulus
    width = (min(len(left), len(right)).bit_length() + 7) // 8

    def encode(support):
        digits = bytearray(width * modulus)
        for index in support:
            digits[width * index] = 1
        return int.from_bytes(digits, "little")

    coefficients = (encode(left) * encode(right)).to_bytes(2 * width * modulus, "little")
    if width == 1:
        return [coefficients[i] + coefficients[i + modulus] for i in range(modulus)]
    return [
        int.from_bytes(coefficients[width*i : width*(i+1)], "little")
        + int.from_bytes(coefficients[width*(i+modulus) : width*(i+modulus+1)], "little")
        for i in range(modulus)
    ]


def restricted_counts(anchors, modulus):
    ordered = cyclic_convolution(anchors, anchors, modulus)
    for a in anchors:
        ordered[(2 * a) % modulus] -= 1
    assert all(n >= 0 and n % 2 == 0 for n in ordered)
    return [n // 2 for n in ordered]


def remaining_deficit_bound(anchors, counts, budget, modulus):
    deficit = [max(0, 2 - count) for count in counts]
    uncovered = {target for target in range(modulus) if deficit[target]}
    gains = cyclic_convolution({(-a) % modulus for a in anchors}, uncovered, modulus)
    gains_outside = sorted((gains[x] for x in range(modulus) if x not in anchors), reverse=True)
    return sum(deficit) - sum(gains_outside[:budget]) - comb(budget, 2)


def test(order, prime, power, all_shifts):
    modulus = order * order + order + 1
    limit = isqrt((169 * modulus - 1) // 37)
    if comb(limit, 2) < 2 * modulus:
        print(f"{order:>2} {modulus:>5} {limit:>3} excluded by pair count", flush=True)
        return None

    D, polynomial = singer(order, prime, power)
    print(f"{order:>2} {modulus:>5} {limit:>3}", end=" ", flush=True)
    gaps, seen = {}, set()
    for shift in range(modulus):
        if not all_shifts:
            if shift in seen:
                continue
            next_shift = shift
            while next_shift not in seen:
                seen.add(next_shift)
                next_shift = (prime * next_shift) % modulus

        anchors = D | {(shift - d) % modulus for d in D}
        budget = limit - len(anchors)
        if budget < 0:
            continue
        counts = restricted_counts(anchors, modulus)
        gap = remaining_deficit_bound(anchors, counts, budget, modulus)
        gaps[budget] = min(gap, gaps.get(budget, gap))
        assert gap > 0, (order, shift, budget, gap)

    assert all_shifts or len(seen) == modulus
    print(f"{sorted(gaps.items())}, polynomial={polynomial}", flush=True)


if __name__ == "__main__":
    arguments = ArgumentParser(description=__doc__)
    arguments.add_argument("--minimum", type=int, default=2)
    arguments.add_argument("--maximum", type=int, default=64)
    arguments.add_argument("--all-shifts", action="store_true")
    options = arguments.parse_args()
    print(" q     v   K  lower bound by budget (additions, gap)")
    for q, p, a in prime_powers(options.minimum, options.maximum):
        test(q, p, a, options.all_shifts)
