"""Finite checks of binary-quadratic splitting and ordered quadruple counts."""
from collections import Counter
from itertools import product


def check(p, a):
    q = p**a
    n = 3*a
    N = q**3-1
    v = q*q+q+1
    zero, one = (0,)*n, (1,)+(0,)*(n-1)
    # Find a primitive polynomial and list powers of its residue X.
    for coeff in product(range(p), repeat=n):
        if coeff[0] == 0:
            continue
        powers = []
        w = one
        while not powers or w != one:
            powers.append(w)
            w = tuple(((w[i-1] if i else 0)-w[-1]*coeff[i]) % p for i in range(n))
        if len(powers) == N:
            break
    assert len(powers) == N
    log = {w:i for i,w in enumerate(powers)}

    def add(*xs):
        return tuple(sum(z) % p for z in zip(*xs))

    def mul(*xs):
        return zero if zero in xs else powers[sum(log[x] for x in xs) % N]

    D = [i for i in range(v) if add(powers[i],powers[q*i % N],powers[q*q*i % N]) == zero]
    assert len(D) == q+1
    K = [zero] + [powers[i*v] for i in range(q-1)]
    e, f = (powers[i] for i in D[:2])
    basis = (mul(e,e),mul(e,f),mul(f,f))
    split = set()
    # Each y projectively corresponds to exactly one normalized binary quadratic.
    seen = set()
    for i in range(3):
        for tail in product(K, repeat=2-i):
            A,B,C = (zero,)*i+(one,)+tail
            y = add(*(mul(c,w) for c,w in zip((A,B,C),basis)))
            j = log[y] % v
            assert j not in seen
            seen.add(j)
            # The roots include [1:0] if A=0 and [x:1] for the affine roots.
            root_count = int(A==zero) + sum(add(mul(A,x,x),mul(B,x),C)==zero for x in K)
            if root_count == 2:
                split.add(j)
    assert len(seen) == v
    T = {(x+y) % v for i,x in enumerate(D) for y in D[i+1:]}
    assert split == T
    ordered = [(x+y) % v for x in D for y in D if x != y]
    quad = Counter((x+y) % v for x in ordered for y in ordered)
    overlap = [len(T & {(2*s-j) % v for j in T}) for s in range(v)]
    assert all(quad[2*s % v] == 4*c for s,c in enumerate(overlap))
    print(f'q={q:2d} v={v:3d} C_0={overlap[0]:3d} range=[{min(overlap)},{max(overlap)}]')


if __name__ == '__main__':
    for p,a in [(2,1),(3,1),(2,2),(5,1),(7,1),(2,3),(3,2),(11,1),(13,1),(2,4)]:
        check(p,a)
