from itertools import combinations
from math import gcd, lcm
from random import Random

from verify import crt, primitive_root


def check(q, a):
    modulus = 3*q
    m = (q-1)//2
    d = 3**(a-1)
    unit_part = m//3**a
    b = primitive_root(q)
    w = pow(b, m//3, q)
    c = pow(unit_part, -1, 3)
    t = crt(1, w, 3, q)
    n = next(n for n in range(6*q+9, 12*q+9) if n % 6 == 2 and n % q == -w % q)
    N = pow(t, n, modulus)
    C = n*pow(t, n-1, modulus) % modulus
    assert (C-1-N*N) % modulus == 0

    classes = []
    blocks = []
    for slope in (1, 2):
        j = next(j for j in range(unit_part, q-1, 2*unit_part)
                 if (d-c*j) % (3*d) == slope)
        r = crt(1, pow(b, j, q), 3, q)
        order = next(k for k in range(1, q) if pow(r, k, modulus) == 1)
        block = lcm(modulus, order, 2)
        classes.append(r)
        blocks.append(block)

    witnesses = []
    for A_target, T in ((1, d), (N, 2*d)):
        quotient_min = next(
            k for k in range(3*d)
            if any((k+k2-T) % (3*d) == 0 for k2 in range(k+1))
        )
        assert quotient_min == (T+1)//2
        for k2 in range(quotient_min+1):
            selected = quotient_min-k2, k2
            for old in range(3, n-2):
                if (old+quotient_min) % 2:
                    continue
                A = pow(t, old, modulus)
                U = old*pow(t, -1, modulus)
                V = (n-old)*pow(t, -1, modulus)
                for r, block, k in zip(classes, blocks, selected):
                    A = A*pow(r, k, modulus) % modulus
                    U += k*pow(r, -1, modulus)
                    V += (block-k)*pow(r, -1, modulus)
                B = N*pow(A, -1, modulus) % modulus
                if A == A_target and (A*U-B) % modulus == (B*V-A) % modulus == 0:
                    witnesses.append((old, *selected))
                    break
            if len(witnesses) == (1 if T == d else 2):
                break
        else:
            raise AssertionError(f'No witness for q={q}, target={T}')
    print(f'q={q}: old class {t}, starting count {n}; '
          f'outside classes {classes}, block lengths {blocks}; '
          f'(old, slope 1, slope 2) witnesses {witnesses}')


def check_density(p, e):
    d = p**e
    modulus = p*d
    units = tuple(s for s in range(1, modulus) if gcd(s, p) == 1)
    rng = Random(modulus)
    if len(units) <= 6:
        samples = [set(subset) for size in range(1, len(units)+1)
                   for subset in combinations(units, size)]
    else:
        samples = [set(rng.sample(units, size)) for size in range(1, len(units)+1)]
    half = {s for s in units if s % p <= (p-1)//2}
    assert len(half)*2 == len(units)
    samples.extend(({1, 2}, half, half | {modulus-1}, set(units)))
    for slopes in samples:
        bound = (modulus-2+len(slopes))//len(slopes)
        reachable = {0}
        minimum = {}
        for k in range(1, bound+1):
            reachable |= {(x+s) % modulus for x in reachable for s in slopes}
            for target in range(d, modulus, d):
                if target in reachable:
                    minimum.setdefault(target, k)
        assert len(reachable) == modulus
        if len(slopes)*2 > len(units):
            assert set(minimum.values()) == {2}
        if slopes == half:
            assert set(minimum.values()) == {3}
    print(f'p={p}, e={e}: density checks passed for {len(samples)} sets')


if __name__ == '__main__':
    check(19, 2)
    check(109, 3)
    for p, e in ((3, 1), (3, 2), (5, 1), (5, 2)):
        check_density(p, e)
