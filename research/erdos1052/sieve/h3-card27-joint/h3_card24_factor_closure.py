"""Exact prime-power component implications for one fixed size-24 H3 support."""

from collections import Counter, deque
from functools import cache
from itertools import combinations, count
from math import prod
import sys

FIXED = (
    5, 7, 11, 17, 23, 29, 37, 41, 47, 53, 59, 61, 71, 83, 89, 101,
    103, 107, 113, 131, 137, 149, 157,
)
EXPONENTS = (2, 3, 4, 5, 6)
DYADIC_WITNESSES = {3: 257, 4: 65537, 5: 641, 6: 67280421310721}


@cache
def factor(n):
    """Return the exact factorization as a tuple of (prime, valuation)."""
    result = []
    for q in (2, 3):
        power = 0
        while n % q == 0:
            n //= q
            power += 1
        if power:
            result.append((q, power))
    for q in count(5, 2):
        if q * q > n:
            break
        power = 0
        while n % q == 0:
            n //= q
            power += 1
        if power:
            result.append((q, power))
    if n > 1:
        result.append((n, 1))
    return tuple(result)


def eligible_z(q):
    return q >= 257 and q % 96 == 65


@cache
def order_two(q):
    """Compute the multiplicative order of 2 modulo the odd prime q."""
    order = q - 1
    for r, _ in factor(order):
        while order % r == 0 and pow(2, order // r, q) == 1:
            order //= r
    return order


def check_z(q):
    order = order_two(q)
    if order % 16:
        return f"z={q} has ord_z(2)={order}, incompatible with 8 | a"
    t = (order & -order).bit_length() - 2
    other = DYADIC_WITNESSES.get(t)
    if other is not None and other != q:
        return (
            f"z={q} has ord_z(2)={order}, so v2(a)={t} "
            f"forces the distinct repeated prime {other}"
        )
    if (q - 1) % (2 ** (t + 2)):
        return f"z={q} has v2(a)={t}, but 2^{t + 2} does not divide z−1"
    return None


def closure(selected, required_simple=(), z=None, *, exact=True, fixed=FIXED):
    """Propagate component and valuation lower bounds implied by selected.

    Each input pair (p,e) contributes the factorization of p**e+1. It can assert
    the exact exponent or just that e divides the actual exponent with odd
    quotient. The latter keeps each factorization a valid lower bound.
    """
    selected = dict(selected)
    pending = deque(selected.items())
    pending.extend((p, 1) for p in required_simple)
    active_simple = set(required_simple)
    incoming = Counter()
    incoming_from = {}
    failure = check_z(z) if z is not None else None
    while pending:
        if failure:
            break
        p, e = pending.popleft()
        if p % 3 == 2 and e % 2:
            failure = f"{p} has odd exponent {e} despite residue 2 mod 3"
            break
        for q, valuation in factor(p**e + 1):
            incoming[q] += valuation
            incoming_from.setdefault(q, []).append((p, e, valuation))
            if q == 2:
                continue
            if q in fixed:
                if exact and q in selected and incoming[q] > selected[q]:
                    failure = f"{q} requires exponent at least {incoming[q]} from {incoming_from[q]}"
                    break
                continue
            if q == 3 or (q % 3 == 2 and not eligible_z(q)):
                failure = f"forbidden prime {q} supplied by {p}^{e}+1"
                break
            if eligible_z(q):
                if z is not None and q != z:
                    failure = f"two distinct outside repeated primes {z} and {q}"
                    break
                z = q
                failure = check_z(z)
                if failure:
                    break
                if exact and q in selected and incoming[q] > selected[q]:
                    failure = f"z={q} requires exponent at least {incoming[q]} from {incoming_from[q]}"
                    break
                continue
            if incoming[q] > 1:
                failure = f"outside prime {q} requires repetition from {incoming_from[q]}"
                break
            if q not in active_simple:
                active_simple.add(q)
                pending.append((q, 1))
        if failure:
            break
    return failure, active_simple, z, incoming


def display_factor(factors):
    return " * ".join(f"{q}^{v}" if v > 1 else str(q) for q, v in factors)


def display_row(p, e, fixed=FIXED):
    failure, simple, z, incoming = closure([(p, e)], fixed=fixed)
    direct = factor(p**e + 1)
    repeat = [(q, v) for q, v in direct if q in fixed]
    outside = [(q, v) for q, v in direct if q not in (*fixed, 2)]
    if failure:
        consequence = failure
    else:
        consequence = ", ".join(f"{q}:{incoming[q]}" for q in fixed if incoming[q])
        if z:
            consequence += f"; z={z}"
    if simple:
        consequence += f"; simple {', '.join(map(str, sorted(simple)))}"
    if z and failure and not failure.startswith(f"z={z} "):
        consequence += f"; z={z}"
    print(
        f"| {p} | {e} | {display_factor(direct)} | {display_factor(repeat) or '—'} "
        f"| {display_factor(outside) or '—'} | {consequence.strip('; ') or '—'} |"
    )


def rejected_seeds(fixed=FIXED):
    """Return divisibility seeds ruling out all odd multiples."""
    return {
        p: tuple(
            e for e in EXPONENTS
            if (p % 3 != 2 or e % 2 == 0)
            and closure([(p, e)], exact=False, fixed=fixed)[0]
        )
        for p in fixed
    }


def display_exclusions(fixed=FIXED):
    print()
    print("| p | Rejected seeds | Least remaining exponent |")
    print("|---:|---|---:|")
    for p, seeds in rejected_seeds(fixed).items():
        e = 2
        while (p % 3 == 2 and e % 2) or any(e % d == 0 and e // d % 2 for d in seeds):
            e += 1
        print(f"| {p} | {', '.join(map(str, seeds)) or '—'} | {e} |")


def display_pairs(fixed=FIXED):
    candidates = tuple(
        (p, e) for p in fixed for e in EXPONENTS
        if (p % 3 != 2 or e % 2 == 0) and not closure([(p, e)], fixed=fixed)[0]
    )
    print()
    print("| Exact exponent choices | Contradiction |")
    print("|---|---|")
    for first, second in combinations(candidates, 2):
        if first[0] != second[0]:
            failure, _, _, _ = closure([first, second], fixed=fixed)
            if failure:
                print(f"| {first}, {second} | {failure} |")


def display_abundance():
    from fractions import Fraction

    from verify_h3_card_mixed_budget_exact import capacity, corrected

    fixed = FIXED[1:]
    _, branches = corrected(fixed, 257, 0)
    both_leaves = dict(factor(13 + 1))[7] + dict(factor(97 + 1))[7]
    assert both_leaves == 3
    assert all(q % 3 == 1 and q not in fixed for q in (13, 97))
    assert all(
        set(dict(factor(q + 1))) <= {2, 7} and q + 1 < 100_000
        for q in (13, 97)
    )
    cases = (
        ("e5=2", branches[0]),
        ("e5=4", branches[1]),
        ("e5≥6 and e7≥3", branches[2] * capacity.ratio(7, 3)),
        ("e5≥6 and e7=2", branches[2] / (1 + Fraction(1, 97))),
    )
    print()
    print("| Case | Upward bound, denominator 10^12 |")
    print("|---|---:|")
    for name, value in cases:
        assert value < 2
        print(f"| {name} | {capacity.tail.base.ceil12(value)} |")


if __name__ == "__main__":
    print("# Component implications for the fixed size-24 H3 support")
    print()
    print("The fixed repeated primes are " + ", ".join(map(str, FIXED)) + ".")
    print("The remaining repeated prime is the H3 witness z.")
    print()
    print("In the closure column, q:k records at least k incoming factors of q.")
    print("Each outside prime congruent to 1 modulo 3 must be simple and supplies the factors of q+1.")
    print("Each outside odd prime congruent to 2 modulo 3 must equal z.")
    print("A rejected seed d excludes every exponent e with e/d an odd integer.")
    print()
    print("| p | e | Factorization of p^e+1 | Fixed odd factors | Outside odd factors | Closure |")
    print("|---:|---:|---|---|---|---|")
    for p in FIXED:
        for e in EXPONENTS:
            if p % 3 != 2 or e % 2 == 0:
                factors = factor(p**e + 1)
                assert prod(q**v for q, v in factors) == p**e + 1
                display_row(p, e)
    display_exclusions()
    display_abundance()
    if "--pairs" in sys.argv:
        display_pairs()
