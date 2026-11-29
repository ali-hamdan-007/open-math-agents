from collections import Counter
from math import gcd, lcm


def primitive_root(prime):
    return next(
        base
        for base in range(2, prime)
        if len({pow(base, i, prime) for i in range(prime - 1)}) == prime - 1
    )


def crt(x, y, p, q):
    return (x + p * ((y - x) * pow(p, -1, q) % q)) % (p * q)


def group_check(p, q, e, coefficient, exact):
    m = (q - 1) // 2
    b = primitive_root(q)
    b_p = primitive_root(p)
    p_logs = {pow(b_p, i, p): i for i in range(p - 1)}
    q_logs = {pow(b, i, q): i for i in range(q - 1)}
    pp, qq = ((p - 1, q - 1) if exact else ((p - 1) // 2, m))
    moduli = pp, qq, 2, p * q
    depth = p**e
    atoms = {}
    old = []
    for r in range(1, p*q):
        if gcd(r, p*q) != 1:
            continue
        j = q_logs[r % q] % m
        u = pow(r, -1, p*q)
        atom = p_logs[r % p] % pp, q_logs[r % q] % qq, 1, u
        atoms[r] = atom
        if j % depth == 0 and (u - coefficient * (j // depth)) % p == 0:
            old.append(atom)

    def shift(state, atom, k):
        return tuple((x + k*y) % mod for x, y, mod in zip(state, atom, moduli))

    states = {(0, 0, 0, 0)}
    for atom in old:
        if atom in states:
            continue
        k = 1
        start = tuple(states)
        while shift((0, 0, 0, 0), atom, k) not in states:
            states.update(shift(state, atom, k) for state in start)
            k += 1

    assert len(states) == pp * (qq // depth) * 2 * q
    assert all(j % depth == 0 and (u-coefficient*(j//depth)) % p == 0
               for _, j, _, u in states)
    counts = Counter()
    for r, atom in atoms.items():
        if atom in old:
            continue
        j, u = atom[1] % m, atom[3]
        # Brute force membership, including product and parity.
        observed = next(k for k in range(1, p*depth+1)
                        if shift((0, 0, 0, 0), atom, k) in states)
        d = depth // gcd(depth, j)
        assert observed == p*d
        kappa = (d*u - coefficient*(d*j//depth)) % p
        assert kappa
        for j0 in (0, depth):
            for parity in (0, 1):
                for deficit in range(p):
                    target = pp-1, j0, parity, crt(
                        coefficient*j0//depth + deficit, q-1, p, q
                    )
                    actual = next(k for k in range(observed)
                                  if shift(target, atom, -k) in states)
                    minimum = d * (deficit * pow(kappa, -1, p) % p)
                    assert minimum == actual
                    if (j0, parity, deficit) == (0, 0, 1):
                        counts[minimum] += 1
    expected = {h*p**s: (p-1)*(q-1)//p**(e-s+1)
                for s in range(e+1) for h in range(1, p)}
    assert dict(counts) == expected
    print((p, q, e, coefficient, 'exact' if exact else 'square'), sorted(counts.items()))


def sharp_example(q, a):
    p = 3
    m = (q-1)//2
    b = primitive_root(q)
    w = pow(b, m//3, q)
    c = pow(m//3**a, -1, 3)
    r_j = (pow(c, -1, 3) if a > 1 else 2*pow(c, -1, 3)) % 3
    r = crt(1, pow(b, r_j, q), 3, q)
    t = crt(1, w, 3, q)
    local_size = next(x for x in range(6, 6*q+1, 6) if x % q == q-1)
    n = next(n for n in range(local_size+3, local_size+3+6*q)
             if n % 6 == 2 and n % q == -w % q)
    N, C = pow(t, n, 3*q), n*pow(t, n-1, 3*q) % (3*q)

    def swaps(size, mod):
        A, B = pow(t, size, mod), pow(t, n-size, mod)
        return (A*size*pow(t, -1, mod)-B) % mod == 0 and (
            B*(n-size)*pow(t, -1, mod)-A) % mod == 0

    assert swaps(4, 3) and swaps(local_size, q)
    assert (C - 1 - N*N) % (3*q) == 0
    roots = [x for x in range(1, q) if (x*x-C*x+N*N) % q == 0]
    assert set(roots) == {1, pow(w, 4, q)}
    assert not any(swaps(k, 3*q) for k in range(3, n-2))
    group_check(p, q, a-1, c, True)
    order_r = next(k for k in range(1, 2*(q-1)+1) if pow(r, k, 3*q)==1)
    block = lcm(3*q, order_r, 2)
    modulus = 3*q
    branch_witnesses = []
    padded_n = n + lcm(modulus, 6)
    for target, k in ((1, 2*3**(a-1)), (N, 3**(a-1))):
        for old_count in range(3, padded_n-2):
            if (old_count+k) % 2:
                continue
            A = pow(t, old_count, modulus)*pow(r, k, modulus) % modulus
            if A != target:
                continue
            B = N*pow(A, -1, modulus) % modulus
            U = old_count*pow(t, -1, modulus) + k*pow(r, -1, modulus)
            V = (padded_n-old_count)*pow(t, -1, modulus) + (block-k)*pow(r, -1, modulus)
            if (A*U-B) % modulus == 0 and (B*V-A) % modulus == 0:
                branch_witnesses.append((old_count, k))
                break
        else:
            raise AssertionError(f'No direct witness for {q}, {target}, {k}')

    print(f'q={q}, a={a}, t={t}, n={n}, local sizes=4,{local_size}, '
          f'outside class={r}, block={block}, '
          f'(old, outside) branch witnesses={branch_witnesses}')


if __name__ == '__main__':
    group_check(3, 19, 1, 1, False)
    group_check(5, 101, 1, 2, True)
    group_check(3, 7, 0, 1, True)
    sharp_example(19, 2)
    sharp_example(109, 3)
