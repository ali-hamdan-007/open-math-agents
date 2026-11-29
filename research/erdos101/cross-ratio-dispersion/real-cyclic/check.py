from math import floor, sqrt


def analyze(a):
    b = min((v for v in range(floor(sqrt(2) * a) - 2, floor(sqrt(2) * a) + 4)
             if v > 0 and v % 3), key=lambda v: abs(v - sqrt(2) * a))
    r, n = a * a, (a * b) ** 2
    anchors = set(range(2 * r)) | set(range(0, n, r))
    assert len(anchors) ** 2 <= 8 * n
    assert n % 3
    used = {}
    for x in range(n):
        h, d = divmod((-x) % n, r)
        if x in anchors or d == 0:
            continue
        pairs = ((d, h * r), (d + r, ((h - 1) * r) % n))
        flat = {v for pair in pairs for v in pair}
        assert len(flat) == 4 and flat <= anchors
        assert all((x + sum(pair)) % n == 0 for pair in pairs)
        used[x] = flat
    carriers = 0
    marks = sorted(used)
    for j, x in enumerate(marks):
        for y in marks[j + 1:]:
            z = (-x - y) % n
            if z <= y or z not in used:
                continue
            if len(used[x] | used[y] | used[z]) == 12:
                carriers += 1
    return n, len(anchors), carriers, 6 * carriers / n**2


if __name__ == "__main__":
    print("n, anchors, carriers, ratio to n^2/6")
    for a in (2, 4, 5, 7):
        print(*analyze(a))
