"""Exact, standard-library verifier for the exceptional repeated-prime branch."""
from math import gcd, isqrt, prod

Z = 167772161
W_MAX = 25085
SMALL = {2, 3, 5, 7, 19, 31, 223, 607}
# Each pair is a primitive-root Lucas certificate with a complete factorization of p-1.
LUCAS = {
    14073749003304961: (14, {2: 25, 3: 1, 5: 1, 27962027: 1}),
    7036874501652481: (7, {2: 24, 3: 1, 5: 1, 27962027: 1}),
    1598335132922881: (14, {2: 10, 3: 1, 5: 1, 11: 1, 139: 1, 257: 1, 264811: 1}),
}

def prime(p):
    if p not in LUCAS:
        return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))
    g, factors = LUCAS[p]
    assert prod(q**e for q, e in factors.items()) == p - 1
    return (all(prime(q) for q in factors) and pow(g, p - 1, p) == 1 and
            all(gcd(pow(g, (p - 1) // q, p) - 1, p) == 1 for q in factors))

# Each row starts with a prime divisor of Z^(2^s)+1; subsequent entries divide q+1.
PATH = {
    1: (14073749003304961, 7036874501652481, 911), 2: (41,),
    3: (17,), 4: (1601,), 5: (8985217, 11), 6: (257,),
    7: (1598335132922881, 17), 8: (26113, 11), 9: (187438081, 13),
    10: (59393, 521), 12: (167116801, 431), 13: (46809089, 3),
}

def check_path(d, path):
    assert all(prime(q) for q in path)
    assert pow(Z, d, path[0]) == path[0] - 1
    for q, r in zip(path, path[1:]):
        assert q > W_MAX and q != Z and (q + 1) % r == 0
    terminal = path[-1]
    if terminal == 3:
        # 3 is simple and 5+1 already supplies it. The path donor is a second factor.
        assert len(path) >= 2 and path[-2] != 5
    else:
        assert terminal < 2100 and terminal not in SMALL

def main():
    assert prime(Z)
    for s, path in PATH.items():
        check_path(2**s, path)
        print(f's={s:2d}  ' + ' -> '.join(map(str, path)))
    # ord_w(Z) has v2 exactly 12 when s=11. Even the weaker condition 4096|w-1
    # leaves only 12289: every other integer in the progression is composite.
    eligible = [w for w in range(2100, W_MAX+1) if (w-1)%4096 == 0 and prime(w)]
    assert eligible == [12289]
    w = eligible[0]
    assert pow(Z, 12288, w) == 1
    assert all(pow(Z, 12288//r, w) != 1 for r in (2, 3))
    check_path(6144, (86017, 41))
    assert set(PATH) | {11} == set(range(1, 14))
    assert 2**15 > W_MAX-1
    print('s=11  w=12289, order=12288, d=6144, 86017 -> 41')
    lifts = [w for w in range(2, W_MAX+1) if pow(w, Z-1, Z*Z) == 1]
    assert not lifts
    print(f'reverse donors: 0 lifts among all {W_MAX-1} integers 2 through {W_MAX}')

if __name__ == '__main__':
    main()
