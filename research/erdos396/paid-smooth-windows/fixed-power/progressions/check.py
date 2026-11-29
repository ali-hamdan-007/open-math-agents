from math import gcd, isqrt, prod

def is_prime(value):
    return value > 1 and all(value % d for d in range(2, 1 + isqrt(value)))

def valuation(value, p):
    result = 0
    while value % p == 0:
        result += 1
        value //= p
    return result

def carry_levels(value, p):
    result = []
    carry = 0
    level = 0
    while value:
        value, digit = divmod(value, p)
        carry = int(2 * digit + carry >= p)
        level += 1
        if carry:
            result.append(level)
    return result

def main():
    # h=3, pairwise coprime degrees (2, 3, 1).
    degrees = (2, 3, 1)
    degree = prod(degrees)
    upper = (2 * len(degrees) * degree) ** 2
    # v_2(A)=4 and v_3(A)=6 meet the exponent congruences.
    coefficient = 2**4 * 3**6
    primes = []
    progression = 0
    modulus = 1
    for j, d, base_coefficient, a in zip(range(1, 4), degrees, (108, 18, 3888), (2, 3, 4)):
        assert j * base_coefficient**d == coefficient
        p, t = next((p, t) for p in range(upper + 1, 2 * upper) if is_prime(p) and p not in primes
                 for t in range(1, p) if (base_coefficient * pow(t, degree // d, p) - 1) % p == 0)
        primes.append(p)
        target = j - p**a
        power = p
        for _ in range(1, 2*a):
            residual, remainder = divmod(target - coefficient * t**degree, power)
            assert remainder == 0
            derivative = coefficient * degree * t**(degree - 1)
            t += power * (residual * pow(derivative, -1, p) % p)
            power *= p
        assert gcd(modulus, power) == 1
        progression += modulus * ((t - progression) * pow(modulus, -1, power) % power)
        modulus *= power
    for t in (progression + modulus, progression + 2 * modulus):
        n = coefficient * t**degree - 1
        window = prod(n - offset for offset in range(3))
        for j, d, p, a, base_coefficient in zip(range(1, 4), degrees, primes, (2, 3, 4), (108, 18, 3888)):
            levels = carry_levels(n, p)
            guaranteed = list(range(a + 1, 2*a + 1))
            assert valuation(window, p) == a
            assert valuation(base_coefficient * t**(degree // d) - 1, p) == a
            assert all(level in levels for level in guaranteed)
            print(f"j={j}, d={d}, p={p}, valuation={a}, guaranteed levels={guaranteed}")

if __name__ == "__main__":
    main()
