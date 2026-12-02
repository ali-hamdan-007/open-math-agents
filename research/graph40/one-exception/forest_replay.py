"""Check the subdivision formula on every labelled simple graph through order 5."""
from itertools import combinations


def enumerate_graphs(n):
    pairs = list(combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        yield [e for i, e in enumerate(pairs) if mask & (1 << i)]


def predicted(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    unseen = set(range(n))
    cycles = 0
    while unseen:
        stack = [unseen.pop()]
        is_cycle = True
        while stack:
            u = stack.pop()
            is_cycle &= len(adj[u]) == 2
            new = unseen.intersection(adj[u])
            unseen.difference_update(new)
            stack.extend(new)
        cycles += is_cycle
    return sum(min(2, len(a)) for a in adj) - cycles


def exhaustive(n, edges):
    # Enumerate half-edge choices directly; test for a cycle before adding each.
    parts = [[] for _ in range(n)]
    for j, edge in enumerate(edges, n):
        for u in edge:
            parts[u].append(j)
    cap = [min(len(adj), 2) for adj in parts]
    suffix = [sum(cap[i:]) for i in range(n + 1)]
    best = 0

    def extend(u, parents, count):
        nonlocal best
        if count + suffix[u] <= best:
            return
        if u == n:
            best = count
            return
        for k in range(cap[u], -1, -1):
            for choice in combinations(parts[u], k):
                new = parents.copy()
                for v in choice:
                    a, b = u, v
                    while new[a] != a:
                        a = new[a]
                    while new[b] != b:
                        b = new[b]
                    if a == b:
                        break
                    new[b] = a
                else:
                    extend(u + 1, new, count + k)
    extend(0, list(range(n + len(edges))), 0)
    return best


if __name__ == '__main__':
    count = 0
    for n in range(1, 6):
        for edges in enumerate_graphs(n):
            assert exhaustive(n, edges) == predicted(n, edges), (n, edges)
            count += 1
    print(f'Checked {count} labelled simple graphs.')
