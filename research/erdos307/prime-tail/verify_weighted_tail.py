from fractions import Fraction
from math import isqrt


def primes_through(limit):
    marked = bytearray(b'\x01') * (limit + 1)
    marked[:2] = b'\0\0'
    for prime in range(2, isqrt(limit) + 1):
        if marked[prime]:
            marked[prime * prime::prime] = b'\0' * (
                (limit - prime * prime) // prime + 1
            )
    return [prime for prime, is_prime in enumerate(marked) if is_prime]


def reciprocal_prefix(primes):
    sums = [Fraction()]
    for prime in primes:
        sums.append(sums[-1] + Fraction(1, prime))
    return sums


def joint_capacity(a, b, r, s, mass):
    total = a + b + mass[r + s]
    lower = a + mass[r + s] - mass[s]
    upper = a + mass[r]
    x = min(upper, max(lower, total / 2))
    return x, total - x


def main():
    primes = primes_through(102_000)
    base = primes[:58]
    assert base[-1] == 271
    left, right = set(), set()
    a = b = Fraction()
    for prime in base:
        if a <= b:
            a += Fraction(1, prime)
            left.add(prime)
        else:
            b += Fraction(1, prime)
            right.add(prime)
    assert 43 in left and 47 in right
    swap = Fraction(1, 43) - Fraction(1, 47)
    a, b = a - swap, b + swap
    assert a < 1 < b and a * b < 1
    r, s = 58, 70
    tail = [prime for prime in primes if prime > 100_000]
    assert tail[r + s - 1] == 101_501
    mass = reciprocal_prefix(tail[:r + s])
    deficit = 1 / b - a
    assert mass[r + s - 1] < deficit <= mass[r + s]
    separate = (a + mass[r]) * (b + mass[s])
    assert separate > 1

    x, y = joint_capacity(a, b, r, s, mass)
    assert x == a + mass[r] and x < y and x * y < 1
    # The gradient weights give the optimal weighted certificate.
    weight_left, weight_right = y, x
    cap = (
        weight_left * (a + mass[r])
        + weight_right * (b + mass[r + s] - mass[r])
    )
    assert cap == 2 * x * y
    assert cap**2 < 4 * weight_left * weight_right

    print(f'Base sums: {float(a):.14f}, {float(b):.14f}')
    print(f'Total capacity minus deficit: {float(mass[r + s] - deficit):+.12e}')
    print(f'Separate side product minus 1: {float(separate - 1):+.12e}')
    print(f'Joint continuous maximum minus 1: {float(x * y - 1):+.12e}')


if __name__ == '__main__':
    main()
