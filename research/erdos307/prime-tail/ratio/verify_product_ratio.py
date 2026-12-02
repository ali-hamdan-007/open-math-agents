from fractions import Fraction
from math import prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify_weighted_tail import joint_capacity, primes_through, reciprocal_prefix


def main():
    primes = primes_through(102_000)
    base = primes[:58]
    assert base[-1] == 271
    a = b = Fraction()
    left, right = [], []
    for prime in base:
        if a <= b:
            a += Fraction(1, prime)
            left.append(prime)
        else:
            b += Fraction(1, prime)
            right.append(prime)

    r, s = 58, 70
    assert len(left) == 28 and len(right) == 30 and 2 in left
    assert (len(right) + s) % 2 == 0
    tail = [prime for prime in primes if prime > 100_000]
    assert tail[r + s - 1] == 101_501
    sums = reciprocal_prefix(tail[:r + s])

    previous = prod(joint_capacity(a, b, r, s, sums))
    assert previous > 1
    bound = b * prod(right) * prod(tail[:s]) / prod(left)
    threshold = 10**6
    assert threshold**r < bound
    improved = prod(joint_capacity(a + Fraction(1, threshold), b, r - 1, s, sums))
    assert improved < 1
    print(f'Previous joint bound minus 1: {float(previous - 1):+.12e}')
    print(f'Product-ratio bound minus 1: {float(improved - 1):+.12e}')


if __name__ == '__main__':
    main()
