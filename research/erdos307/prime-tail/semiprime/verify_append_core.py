from fractions import Fraction
from math import prod

from verify_appendprime import first_product, odd_primes

m = 1412
threshold = Fraction(2 * (first_product - 2), first_product)
gen = odd_primes()
primes = [next(gen) for _ in range(m + 1)]
prefix = primes[:m]
max_mass = sum((Fraction(1, q) for q in prefix), start=Fraction())
slack = max_mass - threshold
mandatory = [q for q in prefix if Fraction(1, q) - Fraction(1, primes[m]) > slack]
largest_bound = 1 // (Fraction(1, prefix[-1]) - slack)
R = prod(mandatory)
T = sum(R // q for q in mandatory)
tail_bound = largest_bound ** (m - len(mandatory))
tail_residue = (-4 * pow(T, -1, R)) % R
assert 0 < tail_bound < tail_residue < R
print(len(mandatory), mandatory[-1], largest_bound, m-len(mandatory))
print(R.bit_length(), tail_residue.bit_length(), tail_bound.bit_length())
