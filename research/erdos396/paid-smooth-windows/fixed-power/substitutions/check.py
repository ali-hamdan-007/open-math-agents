from functools import reduce
from math import gcd, prod

from sympy import Poly, factor_list, factorint, primerange, symbols

s = symbols("s")


def test_binomial(coefficient, degree):
    exponent_gcd = reduce(gcd, factorint(coefficient).values(), 0)
    index = gcd(degree, exponent_gcd)
    irreducible_degrees = sorted(
        Poly(factor, s).degree()
        for factor, multiplicity in factor_list(coefficient * s**degree - 1, s)[1]
        for _ in range(multiplicity)
    )
    assert (len(irreducible_degrees) > 1) == (index > 1)
    assert irreducible_degrees[0] == degree // index
    assert all(value % (degree // index) == 0 for value in irreducible_degrees)
    return index, irreducible_degrees


for degree in [1, 2, 3, 4, 6]:
    index, degrees = test_binomial(4, degree)
    print(f"Unanchored 4*s^{degree}-1: gcd={index}, degrees={degrees}")

# The branch j=1 already splits, and all other branches remain irreducible.
# 5 supplies the anchor valuation 2, as every prime in (h,U] does.
for multiplier in [1, 2, 3, 4]:
    window_degree = 2
    degrees = [1, 1, 1, 2]
    coefficient = 60**2
    expected_indices = [2, 1, 1, 1]
    found_indices = []
    shapes = []
    for j, branch_degree in enumerate(degrees, start=1):
        assert coefficient % j == 0
        valuations = factorint(coefficient // j)
        assert all(value % branch_degree == 0 for value in valuations.values())
        root = prod(prime ** (value // branch_degree) for prime, value in valuations.items())
        index, branch_degrees = test_binomial(root, multiplier * window_degree // branch_degree)
        found_indices.append(index)
        shapes.append(branch_degrees)
    assert found_indices == expected_indices
    print(f"Anchored multiplier {multiplier}: gcds={found_indices}, degrees={shapes}")

for width in range(2, 501):
    if width == 2:
        offsets = [1, 2]
    else:
        offsets = [p for p in primerange(width // 4 + 1, width + 1)][:2]
    assert len(offsets) == 2
    for offset in offsets:
        for other in range(1, width + 1):
            if other == offset:
                continue
            common = gcd(offset, other)
            valuations = [*factorint(offset // common).values(), *factorint(other // common).values()]
            assert reduce(gcd, valuations, 0) == 1
print("Verified two isolated offsets for each width 2 through 500.")

from sympy.ntheory.modular import solve_congruence

branch_degrees = [1, 1, 1, 2]
extra_degrees = [5, 7, 11, 13]
window_degree = 2
coefficient = 60**2
support = factorint(coefficient)
scale = 1
for prime in support:
    constraints = []
    for j, (base, extra) in enumerate(zip(branch_degrees, extra_degrees), 1):
        target = base * extra
        common = gcd(window_degree, target)
        value = factorint(coefficient // j).get(prime, 0)
        assert value % common == 0
        modulus = target // common
        residue = -pow(window_degree // common, -1, modulus) * (value // common)
        constraints.append((residue, modulus))
    exponent, _ = solve_congruence(*constraints)
    scale *= prime ** int(exponent)
for j, (base, extra) in enumerate(zip(branch_degrees, extra_degrees), 1):
    target = base * extra
    values = factorint(coefficient // j)
    scale_values = factorint(scale)
    assert all(
        (values.get(p, 0) + window_degree * scale_values.get(p, 0)) % target == 0
        for p in support
    )
print(f"Scaled fixture creates target degrees {[d*w for d, w in zip(branch_degrees, extra_degrees)]}.")

# Sharing the new prime at j=1 and j=2 obstructs the 2-adic exponent of c.
targets = [5, 5]
assert solve_congruence(*[
    (-pow(window_degree, -1, a) * factorint(coefficient // j).get(2, 0), a)
    for j, a in enumerate(targets, 1)
]) is None
print("Shared new degree 5 at offsets 1 and 2 fails the valuation CRT.")
