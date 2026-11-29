"""Independent Fraction replay of the tightest regions and first size-18 barrier."""

from fractions import Fraction as Q
from itertools import islice
from math import prod
from pathlib import Path
from importlib.util import spec_from_file_location, module_from_spec

basepath = Path(__file__).with_name('verify_h3_weighted_quarter_mass.py')
if not basepath.exists():
    basepath = basepath.with_name('verify-h3-weighted-quarter-mass.py')
spec = spec_from_file_location('weighted_quarter', basepath)
base = module_from_spec(spec)
spec.loader.exec_module(base)


def bound(fixed, b, remaining):
    core = (5, *fixed)
    w0, m, j = base.fixed_bound(core)
    least = tuple(islice((p for p in range(b, 10_000) if base.prime(p)),remaining))
    assert len(least) == remaining
    d0 = 2 * (min(257, b) if remaining else 257)
    c = Q(d0, d0 - 1) + Q(d0, d0 - 2)
    d = Q(257, 256) * prod(Q(p, p - 1) for p in least)
    w = w0 + c * (m + j / 3) / 2 * (d - 1)
    assert 0 <= w < 1
    k = (1 + Q(1, 2**16)) * (1 + Q(1, 257**2))
    k *= prod(1 + Q(1, p*p) for p in (*core, *least))
    return k * base.exp_upper(w)


ROWS = (
    ((7,11,13,23,37,41,47),59,5),
    ((7,11,17,41,53,59,61,71),89,5),
    ((7,11,17,23,37,41,47,79,103),109,5),
    ((7,11,17,23,29,41,53,61,101,103,113),127,4),
    ((7,11,17,23,29,37,41,47,53,59,61,71,83,89,101,103),107,0),
    ((7,11,17,23,29,37,41,47,53,61,71,83),89,0),
)


def main():
    for i,row in enumerate(ROWS):
        value = bound(*row)
        assert (value > 2) == (i == 4)
        print(f'row {i + 1}: {base.ceil12(value)}/10^12')


if __name__ == '__main__':
    main()
