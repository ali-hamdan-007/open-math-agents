"""Verify the Graph 40 constructions using the Python standard library."""
from itertools import combinations, product


def edge(u, v):
    return tuple(sorted((u, v)))


def is_forest(vertices, edges):
    parent = dict.fromkeys(vertices)
    for v in parent:
        parent[v] = v

    def root(v):
        while parent[v] != v:
            v = parent[v]
        return v

    for u, v in edges:
        if u in parent and v in parent:
            a, b = root(u), root(v)
            if a == b:
                return False
            parent[a] = b
    return True


def is_connected(vertices, edges):
    if not vertices:
        return False
    adj = {v: set() for v in vertices}
    for u, v in edges:
        if u in adj and v in adj:
            adj[u].add(v)
            adj[v].add(u)
    seen = {min(vertices)}
    stack = list(seen)
    while stack:
        for neighbor in adj[stack.pop()] - seen:
            seen.add(neighbor)
            stack.append(neighbor)
    return len(seen) == len(vertices)


def is_path(vertices, edges, path):
    return (len(path) == len(set(path))
            and set(path) <= vertices
            and {edge(u, v) for u, v in zip(path, path[1:])} <= edges)


def feedback_number(vertices, edges):
    for size in range(len(vertices) + 1):
        for removed in combinations(sorted(vertices), size):
            if is_forest(vertices.difference(removed), edges):
                return size
    raise AssertionError("Removing every vertex must leave a forest")


def assign_distinct_options(options):
    owners = {}

    def assign(h, visited):
        for w in sorted(options[h]):
            if w in visited:
                continue
            visited.add(w)
            if w not in owners or assign(owners[w], visited):
                owners[w] = h
                return True
        return False

    for h in sorted(options):
        assert assign(h, set())
    return {h: w for w, h in owners.items()}


def low_side_certificate(xs, ys, edges):
    vertices = xs | ys
    neighbors = {v: set() for v in vertices}
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    exceptions = {y for y in ys if len(neighbors[y]) > 2}
    assert all(neighbors[h].isdisjoint(neighbors[j])
               for h, j in combinations(exceptions, 2))
    occupied = set()
    packing = {}
    selected = set()
    for x in sorted(xs):
        free = sorted(neighbors[x] - occupied)
        if len(free) >= 2:
            y, z = free[:2]
            occupied.update((y, z))
            packing[x] = (y, z)
            selected.update((edge(x, y), edge(x, z)))
    centers = set(packing)
    feedback = set(centers)
    if is_forest(vertices - centers, edges):
        if xs - centers:
            x = min(xs - centers)
            selected.add(edge(x, min(neighbors[x])))
        else:
            feedback.remove(min(centers))
        attached_paths = 0
    else:
        # Include every higher-degree Y on a residual cycle. This local test
        # can also admit vertices outside those cycles.
        options = {}
        for h in sorted(exceptions):
            exits = set()
            choices = {}
            for x in sorted(neighbors[h] - centers):
                for w in sorted(neighbors[x] - occupied - exceptions):
                    if len(neighbors[w] - centers) == 2:
                        choices[w] = x
                        exits.add(x)
            if len(exits) >= 2:
                assert h in occupied
                options[h] = choices
        assignment = assign_distinct_options(options)
        for h, w in assignment.items():
            x = options[h][w]
            selected.update((edge(h, x), edge(x, w)))
        h = min(assignment)
        w = assignment[h]
        x_other, = neighbors[w] - {options[h][w]}
        selected.add(edge(w, x_other))
        feedback.update(options)
        attached_paths = len(options)

    assert selected <= edges
    assert is_forest(vertices, selected)
    assert all(sum(v in e for e in selected) <= 2 for v in vertices)
    assert is_forest(vertices - feedback, edges)
    assert len(selected) >= 2 * len(feedback) + 1
    return len(feedback), len(selected), attached_paths


def check_low_side():
    checked = 0
    used_exception = 0
    for left_size in range(1, 7):
        xs = set(range(left_size))
        possible_columns = range(1, 1 << left_size)
        for right_size in range(1, 8 - left_size):
            ys = set(range(left_size, left_size + right_size))
            for columns in product(possible_columns, repeat=right_size):
                high_masks = [mask for mask in columns if mask.bit_count() > 2]
                if any(a & b for a, b in combinations(high_masks, 2)):
                    continue
                edges = {edge(x, y) for y, mask in zip(sorted(ys), columns)
                         for x in xs if mask & (1 << x)}
                if is_connected(xs | ys, edges):
                    _, _, used = low_side_certificate(xs, ys, edges)
                    checked += 1
                    used_exception += used > 0
    xs = set(range(6))
    ys = set(range(6, 21))
    edges = {edge(x, y) for y, pair in zip(sorted(ys), combinations(sorted(xs), 2))
             for x in pair}
    for with_exception in (False, True):
        active_ys = ys | {21} if with_exception else ys
        active_edges = edges | {edge(x, 21) for x in xs} if with_exception else edges
        tau = feedback_number(xs | active_ys, active_edges)
        feedback_size, selected_size, _ = low_side_certificate(xs, active_ys, active_edges)
        assert tau == 4 + with_exception
        print(f"K6 subdivision, exception={with_exception}: tau={tau}, "
              f"constructed feedback set={feedback_size}, linear forest edges={selected_size}")
    assert used_exception > 0
    print(f"Low side: {checked} connected labeled bipartite incidences with n=2..7, "
          f"including {used_exception} that use the exceptional-vertex extension")

    # h1,h2 are 6,7. The first two X vertices are the packed path centers.
    xs, ys = set(range(6)), set(range(6, 12))
    cycle = (6, 2, 10, 5, 7, 4, 11, 3, 6)
    edges = {edge(u, v) for u, v in zip(cycle, cycle[1:])}
    edges.update({edge(6, 0), edge(0, 8), edge(7, 1), edge(1, 9)})
    assert is_connected(xs | ys, edges)
    tau = feedback_number(xs | ys, edges)
    fvs_size, selected_size, attached_paths = low_side_certificate(xs, ys, edges)
    assert tau == 1 and fvs_size == 4 and selected_size == 9 and attached_paths == 2
    print(f"Distance-four example: tau={tau}, attached paths={attached_paths}, "
          f"linear forest edges={selected_size}")


def prism(m):
    columns = 2 * m
    vertices = set(product(range(columns), range(2)))
    edges = {edge((i, a), ((i + 1) % columns, a)) for i, a in vertices}
    edges.update(edge((i, 0), (i, 1)) for i in range(columns))
    return vertices, edges


def shift_columns(vertices, shift, columns):
    return {((i + shift) % columns, a) for i, a in vertices}


def prism_edge_witness(m, uv):
    (i, a), (j, b) = uv
    if i == j:
        rows_removed = {(k, int(k == 2)) for k in range(0, 2 * m, 2)}
        return shift_columns(rows_removed, i - 1, 2 * m)
    even_column = i if i % 2 == 0 else j
    return {(k, 1 - a if k == even_column else 0) for k in range(0, 2 * m, 2)}


def prism_endpoint_witness(m, uv):
    (i, a), (j, b) = uv
    if i == j:
        return shift_columns({(k, 0) for k in range(2, 2 * m, 2)}, i, 2 * m)
    preceding = i if (i + 1) % (2 * m) == j else j
    removed = {(k, 1 - a if k == 2 * m - 1 else 0) for k in range(3, 2 * m, 2)}
    return shift_columns(removed, preceding, 2 * m)


def check_prisms():
    checked_edges = 0
    for m in range(2, 31):
        vertices, edges = prism(m)
        assert len(vertices) == 4 * m
        assert len(edges) == 6 * m
        assert all(sum(v in e for e in edges) == 3 for v in vertices)
        assert all((sum(u) - sum(v)) % 2 == 1 for u, v in edges)
        assert all(is_connected(vertices - {v}, edges) for v in vertices)

        for uv in edges:
            edge_witness = prism_edge_witness(m, uv)
            assert len(edge_witness) == m and not edge_witness.intersection(uv)
            assert not is_forest(vertices - edge_witness, edges)
            assert is_forest(vertices - edge_witness, edges - {uv})

            endpoint_witness = prism_endpoint_witness(m, uv)
            assert len(endpoint_witness) == m - 1 and not endpoint_witness.intersection(uv)
            assert is_forest(vertices - set(uv) - endpoint_witness, edges)
            checked_edges += 1

        q = [(0, 0), (0, 1), (1, 1), (1, 0)]
        assert is_path(vertices, edges, q)
        assert set(q).isdisjoint({(2, 0), (2, 1)})
        assert (sum(q[0]) - sum((2, 1))) % 2 == 1
        assert edge(q[-1], (2, 0)) in edges and edge((2, 0), (2, 1)) in edges
        assert is_forest(vertices - set(q) - {(i, 0) for i in range(3, 2 * m, 2)}, edges)
        hamilton = [(i, 0) for i in range(2 * m)] + [(i, 1) for i in reversed(range(2 * m))]
        assert len(hamilton) == len(vertices) and is_path(vertices, edges, hamilton)

        if m <= 4:
            assert feedback_number(vertices, edges) == m + 1
            assert feedback_number(vertices - set(q), edges) == m - 1
            for uv in (edge((0, 0), (1, 0)), edge((0, 0), (0, 1))):
                assert feedback_number(vertices, edges - {uv}) == m
                assert feedback_number(vertices - set(uv), edges) == m - 1
            print(f"Prism m={m}: independently computed tau={m+1}, "
                  f"tau(edge deletion)={m}, tau(endpoint deletion)={m-1}, "
                  f"tau(four-vertex peel)={m-1}")
    print(f"Prisms m=2..30: checked deletion certificates for {checked_edges} edges")


if __name__ == "__main__":
    check_low_side()
    check_prisms()
