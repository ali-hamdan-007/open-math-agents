"""Check the mod-three table against all assignments of the five prime residues."""
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from verify_asymptotic_gap import cubic_coefficients, remainder


def valid_rows():
    rows = set()
    for p, q, x, y, z in product((1, 2), repeat=5):
        if p == q:
            continue
        moments = (x+y+z, x*y+x*z+y*z, x*y*z)
        if any((2*s-c) % 3 for s, c in zip(moments, cubic_coefficients(p, q))):
            continue
        d = x-q
        for k in range(3):
            if (remainder(p, q, d)+2*(p*p+p-1)*k) % 3:
                continue
            ell = (16*d**3-16*k*d*d+k*k*(d+6-2*q))*pow(32, -1, 3) % 3
            n = 2*ell*(d-k-2)-(k**4-24*k**3)*pow(256, -1, 3)
            assert n % 3 == 0
            rows.add((p,q,x,d % 3,k,ell))
    return sorted(rows)


assert valid_rows() == [(1,2,1,2,1,1),(1,2,2,0,0,0),(2,1,1,0,0,0)]
print(valid_rows())
