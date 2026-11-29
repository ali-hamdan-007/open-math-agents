from functools import cache
from random import Random


def subsets(order):
    return range(1 << order)


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def strict_hall(rows):
    for chosen in subsets(len(rows))[1:]:
        columns = 0
        for u in bits(chosen):
            columns |= rows[u]
        if columns.bit_count() <= chosen.bit_count():
            return False
    return True


def close(rows, alpha):
    full = (1 << alpha) - 1
    rows = [*rows, full]
    while True:
        columns = [sum((row >> i) & 1 for row in rows) for i in range(alpha)]
        for r, row in enumerate(rows):
            eligible = next(
                (i for i in bits(full ^ row)
                 if row.bit_count() + columns[i] >= alpha + 1),
                None,
            )
            if eligible is not None:
                rows[r] |= 1 << eligible
                break
        else:
            return rows


def alternating_path(rows, alpha):
    complete = (1 << alpha) - 1

    @cache
    def extend(last, used_columns, used_rows):
        if used_columns == complete:
            return (last,)
        for u, row in enumerate(rows):
            if used_rows & (1 << u) or not row & (1 << last):
                continue
            for i in bits(row & ~used_columns):
                rest = extend(i, used_columns | (1 << i), used_rows | (1 << u))
                if rest is not None:
                    return last, alpha + u, *rest
        return None

    for i in range(alpha):
        path = extend(i, 1 << i, 0)
        if path is not None:
            return path
    return None


def cyclic_rows(kappa, alpha, rng):
    rows = [
        sum(1 << ((u+i) % alpha) for i in range(kappa))
        for u in range(1, alpha)
    ]
    used_rows = set()
    for missing_column in range(kappa):
        eligible = [
            u for u, row in enumerate(rows)
            if u not in used_rows and not (row >> missing_column) & 1
        ]
        u = rng.choice(eligible)
        rows[u] |= 1 << missing_column
        used_rows.add(u)
    return rows


def check_family():
    rng = Random(199)
    examined = 0
    for kappa in range(3, 7):
        for alpha in range(kappa+2, 2*kappa+2):
            for _ in range(8):
                rows = cyclic_rows(kappa, alpha, rng)
                for u, row in enumerate(rows):
                    missing = list(bits(((1 << alpha)-1) ^ row))
                    if row.bit_count() == kappa and rng.randrange(2):
                        rows[u] |= 1 << rng.choice(missing)
                assert strict_hall(rows)
                assert all(row.bit_count() <= kappa+1 for row in rows)
                assert all(sum((row >> i) & 1 for row in rows) >= kappa
                           for i in range(alpha))
                assert all(row == (1 << alpha)-1 for row in close(rows, alpha))
                path = alternating_path(rows, alpha)
                assert path is not None and len(set(path)) == 2*alpha-1
                examined += 1
        alpha = 2*kappa+2
        rows = cyclic_rows(kappa, alpha, rng)
        assert strict_hall(rows)
        assert close(rows, alpha)[:-1] == rows
        assert alternating_path(rows, alpha) is not None
    print(f'{examined} in-range incidence fixtures close and have independent path witnesses')
    print('Four boundary fixtures at alpha = 2*kappa+2 stall closure and have paths')


def components(adjacency, mask):
    count = 0
    unseen = mask
    while unseen:
        count += 1
        frontier = unseen & -unseen
        unseen ^= frontier
        while frontier:
            following = 0
            for v in bits(frontier):
                following |= adjacency[v] & unseen
            unseen ^= following
            frontier = following
    return count


def strategy_counterexample():
    alpha = 7
    rows = [3, 5, 9, 126, 126, 126]
    order = alpha + len(rows)
    full = (1 << order) - 1
    stable = (1 << alpha) - 1
    clique = full ^ stable
    adjacency = [0] * order
    for u, row in enumerate(rows, alpha):
        adjacency[u] = clique ^ (1 << u) | row
        for i in bits(row):
            adjacency[i] |= 1 << u
    complement = [full ^ row ^ (1 << v) for v, row in enumerate(adjacency)]
    assert components(adjacency, full) == components(complement, full) == 1
    assert strict_hall(rows)
    assert alternating_path(rows, alpha) is None
    assert any((adjacency[v] & adjacency[w]) for v in range(order)
               for w in bits(adjacency[v]))

    connectivity = order
    maximum_independence = maximum_tree = 0
    for mask in subsets(order):
        induced_components = components(adjacency, mask)
        assert induced_components <= order-mask.bit_count()+1
        if induced_components > 1:
            connectivity = min(connectivity, order-mask.bit_count())
        double_edges = sum((adjacency[v] & mask).bit_count() for v in bits(mask))
        if double_edges == 0:
            maximum_independence = max(maximum_independence, mask.bit_count())
        if induced_components == 1 and double_edges == 2*(mask.bit_count()-1):
            maximum_tree = max(maximum_tree, mask.bit_count())
    assert connectivity == 3 and maximum_independence == alpha
    assert order == 2*alpha-1 and alpha >= connectivity+2
    assert 3*connectivity+1 < 2*alpha
    assert maximum_tree > connectivity+2
    print(f'13-vertex strategy counterexample: scattering over {1 << order} deletions, '
          f'connectivity {connectivity}, independence {alpha}, induced tree {maximum_tree}, '
          'no Hamilton path')


if __name__ == '__main__':
    check_family()
    strategy_counterexample()
