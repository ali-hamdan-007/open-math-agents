"""Check the signed Gaussian factorization and residue formulas for odd d <= 51."""
from math import prod
from sympy import I, cyclotomic_poly, divisors, expand, factorint, symbols

x = symbols("x")
w = 1 + I
signed = {}

def norm(z):
    return int(expand(z * z.conjugate()))

def squarefree(n):
    return int(all(e == 1 for e in factorint(n).values()))

def chi(n):
    return 1 if n % 8 in (1, 3) else -1

for d in range(1, 52, 2):
    phi = cyclotomic_poly(d, x)
    # The plus side factors w^n + 1, hence uses Phi_d(-w).
    gp, gm = [norm(phi.subs(x, z)) for z in (-w, w)]
    signed[d] = (gp, gm)
    assert gp * gm == abs(int(phi.subs(x, -4)))
    sd = squarefree(d)
    td = squarefree(d // 3) if d % 3 == 0 else 0
    for j, sign in enumerate((1, -1)):
        f = norm(w**d + sign)
        assert prod(signed[int(e)][j] for e in divisors(d)) == f
        assert f % 3 == (-sign * chi(d)) % 3
        g = (gp, gm)[j]
        residue = (sd ^ td, td)[j]
        assert g % 8 == (5 if residue else 1)
        factored = factorint(g)
        assert all(p % 4 == 1 for p in factored)
        assert sum(e for p, e in factored.items() if p % 8 == 5) % 2 == residue
        if len(factorint(d)) == 1:
            p = next(iter(factorint(d)))
            assert g % 3 == chi(p) % 3
print("Verified signed factorizations, parities, and characters for all 26 odd d <= 51.")
