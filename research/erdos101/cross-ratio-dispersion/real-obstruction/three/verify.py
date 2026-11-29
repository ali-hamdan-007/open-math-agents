from itertools import combinations, product
from math import comb


def partitions(total, maximum):
    if total == 0:
        yield ()
        return
    for part in range(min(total, maximum), 0, -1):
        for tail in partitions(total - part, part):
            yield (part, *tail)


def min_parallel_pairs(k):
    if k == 2:
        return 1
    q, r = divmod(k, 4)
    return (4 - r) * comb(q, 2) + r * comb(q + 1, 2)


def check_lower_bound():
    expected = {22: [], 23: [(9, 1, 1, 1, 1, 1)]}
    for m in (22, 23):
        q, r = divmod(3 * m, 27)
        min_intersections = (27 - r) * comb(q, 2) + r * comb(q + 1, 2)
        cap = m - 18
        q, r = divmod(m, cap)
        max_parallel = q * comb(cap, 2) + comb(r, 2)
        eligible = []
        for parts in partitions(4 * m - 78, 10):
            plane_counts = tuple(e + 2 for e in parts) + (2,) * (39 - len(parts))
            parallel_pairs = sum(map(min_parallel_pairs, plane_counts))
            intersections = sum(comb(k, 2) for k in plane_counts) - parallel_pairs
            if parallel_pairs <= max_parallel and intersections >= min_intersections:
                eligible.append(parts)
        assert eligible == expected[m]
        print(f"m={m}: {eligible}; required intersections ≥{min_intersections}, parallel pairs ≤{max_parallel}")


def add(p, q):
    return tuple((x + y) % 3 for x, y in zip(p, q))


def scale(k, p):
    return tuple(k * x % 3 for x in p)


def line(p, q):
    return frozenset((p, q, scale(2, add(p, q))))


def check_sharpness():
    points = tuple(product(range(3), repeat=3))
    lines = {line(p, q) for p, q in combinations(points, 2)}
    planes = set()
    for carrier in lines:
        p = next(iter(carrier))
        for q in points:
            if q in carrier:
                continue
            offset = add(q, scale(2, p))
            planes.add(frozenset(add(r, scale(k, offset)) for r in carrier for k in range(3)))
    assert len(lines) == 117 and len(planes) == 39

    exclusions = {(1, 0, 0): 0, (0, 1, 0): 0, (1, 1, 0): 1, (1, 2, 0): 2}
    omitted = set()
    for carrier in lines:
        p, q, _ = sorted(carrier)
        d = add(q, scale(2, p))
        if d in exclusions and p[2] != exclusions[d]:
            omitted.add(carrier)
    assert len(omitted) == 24
    counts = []
    for plane in planes:
        missing = [carrier for carrier in omitted if carrier <= plane]
        counts.append(len(missing))
        if len(missing) == 2:
            assert not missing[0] & missing[1]
        assert all(any(p not in carrier for carrier in missing) for p in plane)
    assert sorted(counts) == [2] * 36 + [6, 9, 9]
    print("24 omissions attain the local bound; plane counts are 36 copies of 2, then 6, 9, 9")


if __name__ == "__main__":
    check_lower_bound()
    check_sharpness()
