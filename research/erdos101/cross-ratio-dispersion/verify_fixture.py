#!/usr/bin/env python3
"""Exhaust the planar incidences of a small rational three-copy example."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd
from random import Random


def norm_sq(point):
    return sum(coordinate**2 for coordinate in point)


def distance_sq(left, right):
    return norm_sq(tuple(x - y for x, y in zip(left, right)))


def line_key(left, right):
    x, y = left
    u, v = right
    a, b, c = y - v, u - x, x * v - u * y
    divisor = gcd(a, b, c)
    if a < 0 or (a == 0 and b < 0):
        divisor = -divisor
    return (a // divisor, b // divisor, c // divisor)


def planar_lines(points):
    lines = defaultdict(set)
    for left, right in combinations(points, 2):
        lines[line_key(left, right)].update((left, right))
    return lines


def shape(points):
    coordinates = [x for x, _ in points]
    if len(set(coordinates)) == 1:
        coordinates = [y for _, y in points]
    return max(
        Fraction((a - c) * (b - d), (a - d) * (b - c))
        for a, b, c, d in permutations(coordinates)
    )


def source_fours(points):
    for a, b, c, d in combinations(sorted(points), 4):
        pivot = next(i for i in range(len(a)) if a[i] != b[i])
        if all(
            (other[i] - a[i]) * (b[pivot] - a[pivot])
            == (other[pivot] - a[pivot]) * (b[i] - a[i])
            for other in (c, d)
            for i in range(len(a))
        ):
            yield frozenset((a, b, c, d))


def main():
    shells = defaultdict(list)
    for point in product(range(1, 5), repeat=3):
        shells[norm_sq(point)].append(point)
    inner = max(shells.values(), key=len)
    distance_counts = Counter(distance_sq(a, b) for a, b in combinations(inner, 2))
    distance, designated_count = distance_counts.most_common(1)[0]
    pairs = [(a, b) for a, b in combinations(inner, 2) if distance_sq(a, b) == distance]

    random = Random(101)
    planar_union = set()
    expected_fours = set()
    for index in range(3):
        numerator, denominator = 6 + index, 3
        source = {tuple(2 * denominator * x for x in point) for point in inner}
        outer = set()
        for a, b in pairs:
            for sign in (-1, 1):
                outer.add(tuple(
                    denominator * (x + y) + sign * numerator * (x - y)
                    for x, y in zip(a, b)
                ))
        assert len({norm_sq(point) for point in source}) == 1
        assert len({norm_sq(point) for point in outer}) == 1
        assert not source & outer
        source.update(outer)
        intrinsic = list(source_fours(source))
        matrix = [[random.randrange(1, 500) for _ in range(3)] for _ in range(2)]
        offset = [random.randrange(-10000, 10000) for _ in range(2)]
        projected = {
            point: tuple(sum(x * y for x, y in zip(row, point)) + shift
                         for row, shift in zip(matrix, offset))
            for point in source
        }
        assert len(set(projected.values())) == len(source)
        assert not planar_union.intersection(projected.values())
        planar_union.update(projected.values())
        image_fours = {frozenset(projected[point] for point in four) for four in intrinsic}
        expected_fours.update(image_fours)
        expected_shape = Fraction((numerator + denominator)**2, (numerator - denominator)**2)
        assert sum(shape(four) == expected_shape for four in image_fours) == designated_count

    line_sizes = [len(points) for points in planar_lines(planar_union).values()]
    assert max(line_sizes) == 4
    all_fours = {
        frozenset(points) for points in planar_lines(planar_union).values() if len(points) == 4
    }
    assert all_fours == expected_fours
    shapes = Counter(shape(four) for four in all_fours)
    print(f"Inner shell: {len(inner)} points, modal distance squared {distance}, {designated_count} pairs.")
    print(f"Plane: {len(planar_union)} points, {len(all_fours)} four-point lines, no five collinear.")
    print("Cross-ratio class multiplicities:", sorted(shapes.items()))


if __name__ == "__main__":
    main()
