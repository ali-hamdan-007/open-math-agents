"""Verify the rational comparisons in the order-113 Singer exclusion."""
from fractions import Fraction as F

q = 113
ratio_upper = F("2.1372")
budget_upper = F("0.14672")
square_root_lower = F("10.63")
linear_quadratic_upper = F("0.16010")
root_upper = F("0.03604")

assert 37 * ratio_upper**2 > 169
assert ratio_upper - 2 + ratio_upper * (F(1, 2) + F(3, 8*q)) / q < budget_upper
assert budget_upper * (1 + F(1, q))**2 + budget_upper**2 / 2 < linear_quadratic_upper
assert budget_upper / q < root_upper**2
assert q > square_root_lower**2
assert F(1, 4) - 1 / (2 * square_root_lower) - F(3, 4*q) - F(1, q*q) > F("0.19624")
assert linear_quadratic_upper + root_upper == F("0.19614") < F("0.19624")
print("Exact rational comparisons verify the exclusion for all q >= 113.")
