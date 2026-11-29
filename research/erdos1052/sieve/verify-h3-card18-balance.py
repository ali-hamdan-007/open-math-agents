"""Rebuild the 127 size-18 estimates and the 5-adic corrections as Fractions."""

from fractions import Fraction as Q
from pathlib import Path
from importlib.util import spec_from_file_location, module_from_spec

here = Path(__file__).parent
path = here/'verify-h3-card-tail-exact.py'
spec = spec_from_file_location('replay',path)
replay = module_from_spec(spec)
spec.loader.exec_module(replay)


def main():
    path = here/'h3-card18-survivors.txt'
    rows = []
    for line in path.read_text().splitlines():
        if not line.startswith('tuple '):
            continue
        left, right = line.split('; upper ')
        fixed = tuple(map(int, left.split()[1:]))
        upper = Q(int(right.split('/')[0]),10**12)
        assert len(fixed) == 16 and tuple(sorted(set(fixed))) == fixed
        value = replay.bound(fixed, 257, 0)
        assert 2 <= value <= upper
        rows.append((fixed, value, upper))
    assert len(rows) == len({fixed for fixed, _, _ in rows}) == 127
    common = set.intersection(*(set(fixed) for fixed, _, _ in rows))
    assert common == {7,11,17,23,29,37,41,47,53,61,71,83}
    ceiling = max(upper for fixed, value, upper in rows)
    assert ceiling == Q(2007768097916,10**12)
    assert max(fixed[-1] for fixed, value, upper in rows) == 337
    print('127 distinct survivors; common:', sorted(common))
    print('maximum unrounded estimator, rounded up:',replay.base.ceil12(max(v for _,v,_ in rows)),'/10^12')
    for case in (((5,4),),((7,3),),((17,4),(23,4))):
        corrected = ceiling
        for p,e in case:
            corrected *= (1+Q(1,p**e))/(1+Q(1,p*p))
        assert corrected < 2
        print(case,corrected,'< 2')


if __name__ == '__main__':
    main()
