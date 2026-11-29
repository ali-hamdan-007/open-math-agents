"""Exact integer checks used in the clean unary seed-chain checkpoint."""

from math import isqrt, lcm


def prime_divisors(n):
    factors = set()
    p = 2
    while p * p <= n:
        while n % p == 0:
            factors.add(p)
            n //= p
        p += 1
    if n > 1:
        factors.add(n)
    return factors


def is_prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def valuation(n, p):
    exponent = 0
    while n % p == 0:
        exponent += 1
        n //= p
    return exponent


def main():
    chain_exponents = (3, 5, 13, 19)
    chains = [(2 ** (k + 1) - 3, 2**k - 1, k) for k in chain_exponents]
    a0 = lcm(*[(root - 1) // 2 for root, _, _ in chains])
    a1 = lcm(*[(root - 1) // 2 for root, _, k in chains if k != 13])
    marked = {p for root, leaf, _ in chains for p in (root, leaf)}
    assert len(marked) == 2 * len(chains)

    print("root leaf leaf_exponent half_order seed_residue_mod_root_squared")
    for root, leaf, k in chains:
        assert is_prime(root) and is_prime(leaf)
        assert root % 3 == leaf % 3 == 1
        assert root + 1 == 2 * leaf and leaf + 1 == 2**k
        order = root - 1
        assert pow(2, order, root) == 1
        assert all(pow(2, order // p, root) != 1 for p in prime_divisors(order))
        half_order = order // 2
        assert a0 % order == half_order
        assert pow(2, a0, root) == root - 1
        residue = pow(2, a0, root**2)
        assert (residue == root**2 - 1) == (root == 13)
        if k != 13:
            assert pow(2, a1, root) == root-1
            assert pow(2, a1, root**2) != root**2 - 1
        assert pow(2, a0, leaf) != leaf - 1
        assert sum((1 + p) % root == 0 for p in marked) == 0
        assert sum((1 + p) % leaf == 0 for p in marked) == 1
        print(root, leaf, k, half_order, residue)

    assert a0 % 60 == 30
    assert (2**30 + 1) % 25 == 0
    assert 8190 % (2 * 78) == 78 and (2**78 + 1) % (13**2) == 0
    assert (2**14 + 1) % 5 == (2**14 + 1) % 29 == (29 + 1) % 5 == 0

    paths = ((13, 7), (41, 7), (1321, 661, 331, 83, 7))
    paths_before_leaf = [set(path[:-1]) for path in paths]
    assert len(set.union(*paths_before_leaf)) == sum(map(len, paths_before_leaf))
    for path in paths:
        assert (2**30 + 1) % path[0] == 0
        assert all(is_prime(p) for p in path)
        assert all(q < p and (p + 1) % q == 0 for p, q in zip(path, path[1:]))

    weight = sum(valuation(p + 1, 2) for p in marked)
    print("four-chain common exponent, with the root-13 valuation defect", a0)
    print("three-chain exact exponent, omitting 16381", a1)
    print("marked shift weight", weight)
    print("exact arithmetic checks passed")


if __name__ == "__main__":
    main()
