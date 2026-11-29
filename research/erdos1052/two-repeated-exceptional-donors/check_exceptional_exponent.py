"""Verify the 13 prime paths excluding v2(v_z(n))<14 at z=167772161."""
from check_exceptional import PATH, check_path

paths = dict(PATH)
paths[11] = (2709200437249, 151)
paths[13] = (2317762561, 74897, 73)
assert set(paths) == set(range(1, 14))
for s in sorted(paths):
    check_path(2**s, paths[s])
    print(f'{s:2d}  ' + ' -> '.join(map(str, paths[s])))
print('16384 divides v_z(n); total simple z donation is at least 16383')
