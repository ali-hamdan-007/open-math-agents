from fractions import Fraction
from math import isqrt


def primes_through(limit):
    marked = bytearray(b'\x01') * (limit+1)
    marked[:2] = b'\0\0'
    for p in range(2, isqrt(limit)+1):
        if marked[p]:
            marked[p*p::p] = b'\0' * ((limit-p*p)//p+1)
    return [p for p, prime in enumerate(marked) if prime]


def deficit(a, b):
    a, b = sorted((a, b))
    assert a*b < 1
    return 2-a-b if b <= 1 else 1/b-a


def first_threshold(primes, threshold):
    mass = Fraction()
    for i, p in enumerate(primes, 1):
        if mass < threshold <= mass + Fraction(1, p):
            return i, p
        mass += Fraction(1, p)
    raise AssertionError('Search interval ends below the threshold')


if __name__ == '__main__':
    primes = primes_through(110_000)
    base = primes[:58]
    assert base[-1] == 271
    candidates = [p for p in primes if p > 100_000]
    a = b = Fraction()
    for p in base:
        if a <= b:
            a += Fraction(1, p)
        else:
            b += Fraction(1, p)
    for label, delta, expected in (
        ('arbitrary partition', 2-a-b, (127, 101_489)),
        ('greedy partition', deficit(a, b), (128, 101_501)),
    ):
        answer = first_threshold(candidates, delta)
        assert answer == expected
        print(f'{label}: deficit {float(delta):.12f}, minimum tail count '
              f'{answer[0]}, maximum prime at least {answer[1]}')
