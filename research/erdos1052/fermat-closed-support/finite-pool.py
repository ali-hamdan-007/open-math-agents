"""Certify the width-79 gap for primes below 2^96 using reciprocal loss.

All pruning comparisons round outwards to integer multiples of 2^-150.
Run python bounded.py in the same directory as verify.py, without -O.
"""
from functools import lru_cache
from time import monotonic
from verify import candidates, SMALL_PRIMES

LIMIT = 2**96
SCALE = 2**150
WINDOW = 2**79
LOW = 243 * 2**72 - 1


@lru_cache(600000)
def fermat_filter(n):
    """Every prime passes trial division and Fermat's congruence."""
    if any(n != p and n % p == 0 for p in SMALL_PRIMES):
        return False
    return all(pow(a, n, n) == a % n for a in (2, 3, 5, 7))


@lru_cache(600000)
def loss(q):
    # Ceil of SCALE * (1 - 1 / ((q+1)/(q-1))).
    return (2*SCALE + q) // (q + 1)


# A smooth terminal n has n+1=2^e; n < 2^96 forces e <= 96.
PURE = tuple((1 << e) - 1 for e in range(1, 97)
             if (1 << e) - 1 >= 5 and fermat_filter((1 << e) - 1))


def pure_loss(lower):
    return sum(loss(n) for n in PURE if n >= lower)


def search():
    nodes = leaves = 0
    max_depth = 0
    tree_bits = bytearray()
    def mark(internal):
        i = nodes - 1
        if i % 8 == 0:
            tree_bits.append(0)
        if internal:
            tree_bits[-1] |= (1 << (i % 8))

    start = monotonic()

    def visit(holes, budget, num, den, lower, depth):
        nonlocal nodes, leaves, max_depth
        max_depth = max(max_depth, depth)
        nodes += 1
        if not nodes % 500000:
            print(nodes, leaves, round(monotonic() - start, 1), flush=True)
        gap = 243*den - 128*num
        narrow = LOW*den - WINDOW*num
        assert gap > 0 and narrow > 0
        lower = max(lower, (128*num + gap - 1)//gap)
        cutoff = min(LIMIT-1, max(300, 12*(len(holes)+budget+5)*WINDOW*num//narrow))
        beyond = max(lower, cutoff+1)
        fallback = loss(beyond) if beyond < LIMIT else 0
        hole_loss = [fallback] * len(holes)
        paid_loss = fallback
        total_loss = pure_loss(lower)
        first = None
        rows = candidates(holes, budget, lower, cutoff, keep_prime=fermat_filter,
                          filter_pure_exponents=False)
        for n, cost, mask in rows:
            if first is None or n < first[0]:
                first = n, cost, mask
            bound = loss(n)
            if mask:
                index = (mask & -mask).bit_length()-1
                hole_loss[index] = max(hole_loss[index], bound)
            elif cost:
                paid_loss = max(paid_loss, bound)
        total_loss += sum(hole_loss) + budget * paid_loss
        if num * WINDOW * SCALE < den * LOW * (SCALE - total_loss):
            mark(False)
            leaves += 1
            return
        if first is None:
            raise RuntimeError(('upper bound inconclusive', holes, budget, lower, cutoff))
        mark(True)
        n, cost, mask = first
        remaining = tuple(q for i, q in enumerate(holes) if not (mask >> i & 1))
        visit(remaining + (n,), budget-cost, num*(n+1), den*n, n+1, depth+1)
        visit(holes, budget, num, den, n+1, depth+1)

    visit((), 4, 1, 1, 5, 0)
    assert nodes == 2*leaves-1
    assert (nodes, leaves, max_depth) == (3699887, 1849944, 109)
    import hashlib
    import zlib
    compressed = zlib.compress(tree_bits, 9)
    print("CLOSED", nodes, leaves, "max_depth", max_depth,
          "bytes", len(tree_bits), "zlib", len(compressed),
          "sha256", hashlib.sha256(tree_bits).hexdigest(), flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    search()
