from itertools import combinations, product


def add(p, q):
    return tuple((x + y) % 3 for x, y in zip(p, q))


def scale(k, p):
    return tuple(k * x % 3 for x in p)


def direction(p, q):
    return add(q, scale(2, p))


def affine_line(p, q):
    return frozenset(add(p, scale(r, direction(p, q))) for r in range(3))


def good(line):
    points = list(line)
    t = len(points[0]) // 2
    d = direction(*points[:2])
    c, e = d[:t], d[t:]
    zero = (0,) * t
    if c == zero or e == zero or e == c:
        return False
    excluded_b = {add(scale(r, c), scale(s, e)) for r, s in product(range(3), repeat=2)}
    for p in points:
        a, b = p[:t], p[t:]
        if a == zero or b in excluded_b or a == b:
            return False
    return True


def check_local():
    points = list(product(range(3), repeat=2))
    lines = {affine_line(p, q) for p, q in combinations(points, 2)}
    assert len(lines) == 12
    target = frozenset((i, 0) for i in range(3))
    for shift in range(3):
        bases = [{(i, row) for i in range(3)} for row in (1, 2)]
        left = [(i, 1) for i in range(3)]
        right = [((i + shift) % 3, 2) for i in range(3)]
        unused = {affine_line(left[i], right[i]) for i in range(3)}
        cross = {affine_line(left[i], right[j]) for i in range(3) for j in range(3) if i != j}
        intersections = set()
        for i, j in combinations(range(3), 2):
            intersections.update(affine_line(left[i], right[j]) & affine_line(left[j], right[i]))
        assert intersections == target
        assert len(cross) == 6 and not (cross & unused)
        assert all(frozenset(base) in lines for base in bases)
    for k in range(2, 13):
        for omissions in combinations(lines, k):
            intersections = sum(bool(a & b) for a, b in combinations(omissions, 2))
            if k == 2 and intersections:
                continue
            assert 5 * intersections <= 27 * (k - 2)
    print("12 affine lines, 3 Pappus choices, and all permitted omission masks verified")


def check_small_planes():
    points = list(product(range(3), repeat=4))
    lines = {affine_line(p, q) for p, q in combinations(points, 2)}
    good_lines = {line for line in lines if good(line)}
    assert len(good_lines) == 24
    planes = set()
    for line in lines:
        p, q, _ = list(line)
        d = direction(p, q)
        for r in points:
            if r in line:
                continue
            e = direction(p, r)
            plane = frozenset(
                add(p, add(scale(i, d), scale(j, e)))
                for i, j in product(range(3), repeat=2)
            )
            planes.add(plane)
    assert len(planes) == 1170
    assert all(sum(line <= plane for line in good_lines) < 12 for plane in planes)
    w = (0, 0, 1)
    plane = set()
    for i, j in product(range(3), repeat=2):
        u = add(scale(2, w), (i, j, 0))
        plane.add(u + scale(2, u))
    plane_lines = {affine_line(p, q) for p, q in combinations(plane, 2)}
    assert len(plane_lines) == 12 and all(map(good, plane_lines))
    print("t=2: 1,170 planes, 0 completely good. t=3: explicit 12-line good plane verified")


if __name__ == "__main__":
    check_local()
    check_small_planes()
