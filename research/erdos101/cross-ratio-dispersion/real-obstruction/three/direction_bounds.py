from functools import cache
from math import prod


@cache
def gaussian(n, k):
    """Number of k-dimensional linear subspaces of F_3^n."""
    numerator = prod(3 ** (n - i) - 1 for i in range(k))
    denominator = prod(3 ** (i + 1) - 1 for i in range(k))
    return numerator // denominator


def ceiling_ratio(numerator, denominator):
    return -(-numerator // denominator)


def number_of_affine_lines(dimension):
    n = 3**dimension
    return n * (n - 1) // 6


def rejects_total(projective_dimension, total_weight, hyperplane_bound):
    t = projective_dimension
    bounds = {t - 1: hyperplane_bound}
    for r in range(t - 1, -1, -1):
        if r not in bounds:
            bounds[r] = 0
            for s in range(r + 1, t):
                a = gaussian(t - r, s - r)
                b = gaussian(t - r - 1, s - r - 1)
                incidence_bound = ceiling_ratio(a * bounds[s] - b * total_weight, a - b)
                bounds[r] = max(bounds[r], incidence_bound)

        all_flats = gaussian(t + 1, r + 1)
        flats_through_point = gaussian(t, r)
        if bounds[r] * all_flats > total_weight * flats_through_point:
            return True
    return False


def next_lower_bound(dimension, previous):
    t = dimension - 1
    hyperplane_bound = 3 * previous
    starting_total = ceiling_ratio(gaussian(t + 1, 1) * hyperplane_bound, gaussian(t, 1))
    for candidate in range(starting_total, number_of_affine_lines(dimension) + 1):
        if not rejects_total(t, candidate, hyperplane_bound):
            return candidate
    raise AssertionError("Omitting all lines must satisfy the incidence tests")


if __name__ == "__main__":
    lower_bound = 24
    expected = (225, 2046, 18468, 166371, 1497804,
                13481613, 121338636, 1092060063, 9828577566)
    for dimension, count in enumerate(expected, 4):
        lower_bound = next_lower_bound(dimension, lower_bound)
        assert lower_bound == count
        lines = number_of_affine_lines(dimension)
        print(f"{dimension}: {lower_bound}/{lines} = {lower_bound / lines:.12f}")
