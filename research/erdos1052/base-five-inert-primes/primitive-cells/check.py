"""Check exact cyclotomic cell evaluations against the local order formula."""

from math import isqrt


def order_of_five(prime):
    residue = 5 % prime
    order = 1
    while residue != 1:
        residue = residue * 5 % prime
        order += 1
    assert (prime - 1) % order == 0
    return order


def valuation(value, prime):
    count = 0
    while value % prime == 0:
        count += 1
        value //= prime
    return count


def odd_primes(bound):
    return [
        p for p in range(3, bound + 1, 2)
        if p != 5 and all(p % j for j in range(3, isqrt(p) + 1, 2))
    ]


def predicted_valuation(x, dyadic_order, d, p, order):
    if order % dyadic_order or order // dyadic_order % 2 == 0:
        return 0
    primitive_index = order // dyadic_order
    if d % primitive_index:
        return 0
    ratio = d // primitive_index
    if ratio == 1:
        return valuation(x**primitive_index + 1, p)
    if ratio == p**valuation(ratio, p):
        return 1
    return 0


def main():
    primes = odd_primes(997)
    orders = {p: order_of_five(p) for p in primes}
    fixtures = {(1, 13): 13, (1, 169): 13, (1, 333): 37, (2, 313): 313}
    check_count = 0
    exceptions = []
    for t in range(1, 5):
        dyadic_order = 2**(t + 1)
        x = 5**(2**t)
        cells = {}
        for d in range(1, 350, 2):
            value = x**d + 1
            for k, cell in cells.items():
                if d % k == 0:
                    value, remainder = divmod(value, cell)
                    assert remainder == 0
            cells[d] = value
            assert valuation(value, 2) == (d == 1)
            assert value % 3 == (2 if d == 1 else 1)
            exceptional_primes = []
            for p, order in orders.items():
                actual = valuation(value, p)
                expected = predicted_valuation(x, dyadic_order, d, p, order)
                assert actual == expected, (t, d, p, actual, expected)
                check_count += 1
                if actual and order != dyadic_order * d:
                    exceptional_primes.append(p)
                    assert actual == 1 and d % p == 0
                    assert not any(d % other == 0 for other in primes if other > p)
            assert len(exceptional_primes) <= 1
            if (t, d) in fixtures:
                p = fixtures[t, d]
                assert exceptional_primes == [p]
                primitive_index = orders[p] // dyadic_order
                assert cells[primitive_index] % p == 0
                exceptions.append((t, d, p, primitive_index))
    assert len(exceptions) == len(fixtures)
    print(f"Checked {check_count} prime-cell valuations.")
    print("Overlapping support fixtures (t, cell index, prime, primitive index):")
    for fixture in exceptions:
        print(*fixture)


if __name__ == "__main__":
    main()
