"""Exact source-balance and joint-capacity replay for the size-26 barrier."""

from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations
from math import prod
from pathlib import Path

import h3_card24_factor_closure as factor_check
import h3_card_joint_source_probe as joint_check
import verify_h3_card_mixed_budget_exact as mixed
import verify_h3_card_seven_sources as seven

FIXED = (
    7, 11, 17, 23, 29, 37, 41, 47, 53, 59, 61, 71, 83, 89, 101, 103, 107,
    113, 131, 137, 151, 157, 167, 173,
)
REPEATED = (5, *FIXED)
FIVE_LEAVES = (19, 79, 199, 499)
OVER_SUPPLIES = (
    (((17, 2), (29, 2), (41, 2)), 29),
    (((29, 2), (41, 2), (157, 2)), 29),
    (((7, 2), (71, 2)), 7),
    (((7, 2), (61, 2), (151, 2)), 7),
    (((11, 2), (23, 4), (101, 2)), 11),
)


def check_leaf_groups():
    seven.check_leaves()
    for q in FIVE_LEAVES:
        assert q % 6 == 1 and mixed.capacity.tail.base.prime(q)
        assert q + 1 <= mixed.capacity.tail.base.CUTOFF
        assert all(p in (2, 5) for p, _ in factor_check.factor(q + 1))


def joint_cases(fixed, start, remaining, target_groups=seven.targets):
    """Return unrounded bounds and the low-budget maximizing assignments."""
    ordinary = mixed.capacity.tail.bound(fixed, start, remaining)
    five_leaves = tuple(q for q in FIVE_LEAVES if q not in fixed)
    assert not set(FIVE_LEAVES).intersection(q for group in target_groups.values() for q in group)
    active_groups = {p: tuple(q for q in qs if q not in fixed)
                     for p, qs in target_groups.items() if p in fixed}
    actors = tuple(p for p in fixed if p in active_groups or p % 5 in (2, 3))
    costs = {p: seven.valuation(p*p+1, 5) for p in actors}
    options = {}
    for p in actors:
        group = active_groups.get(p, ())
        regular = 1 / (1 + seven.loss(p, 2, group))
        elevated = mixed.capacity.ratio(p, 4)
        if p % 3 == 1:
            elevated = max(elevated, mixed.capacity.ratio(p, 3) / (1 + seven.loss(p, 3, group)))
        options[p] = regular, elevated

    # Enumerate the charged repeaters as subsets, independent of the C++ DP.
    uncharged = tuple(p for p in actors if costs[p] == 0)
    charged = tuple(p for p in actors if costs[p] > 0)
    independent = prod(max(options[p]) for p in uncharged)
    bounds = []
    maximizing = []
    for budget in (2, 4):
        force13 = Fraction(1, 51) if budget == 2 and 7 in fixed and 13 not in fixed else Fraction()
        feasible = []
        for count in range(min(len(charged), budget) + 1):
            for paid in combinations(charged, count):
                spare = budget - sum(costs[p] for p in paid)
                if spare < 0:
                    continue
                correction = independent * prod(options[p][p not in paid] for p in charged)
                correction /= 1 + force13 + seven.loss(5, spare, five_leaves)
                feasible.append((correction, paid, spare))
        correction, paid, spare = max(feasible)
        bounds.append(ordinary * mixed.capacity.ratio(5, budget) * correction)
        maximizing.append((budget, paid, spare))
    high = prod(max(options[p]) for p in active_groups)
    bounds.append(ordinary * mixed.capacity.ratio(5, 6) * high)
    return tuple(bounds), tuple(maximizing)


def replay_search(path):
    """Replay the tightest closed region and any barrier printed by the C++ checker."""
    for line in path.read_text().splitlines():
        region, bound_text = line.split("; upper ")
        round_bound = Fraction(bound_text.removesuffix("/10^12")) / 10**12
        if region.startswith("barrier"):
            fixed = tuple(map(int, region.split()[1:]))
            start, remaining = 257, 0
        else:
            info, primes = region.split(" max_closed")
            fields = dict(field.split("=") for field in info.split())
            fixed = tuple(map(int, primes.split()))
            start, remaining = int(fields["tail_start"]), int(fields["remaining"])
        cases, _ = joint_cases(fixed, start, remaining)
        assert max(cases) <= round_bound
        ceilings = tuple(map(mixed.capacity.tail.base.ceil12, cases))
        print(f"{region}; exact branch ceilings {ceilings}/10^12")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--pairs", action="store_true")
    parser.add_argument("--search-output", type=Path)
    args = parser.parse_args()
    if args.search_output is not None:
        replay_search(args.search_output)
        return
    check_leaf_groups()
    print("# Size-26 fixed support")
    print()
    print("The repeated primes are " + ", ".join(map(str, REPEATED)) + " and the H3 witness z.")
    print("An outside prime congruent to 1 modulo 3 has exponent one and contributes its successor q+1.")
    print("An outside prime congruent to 2 modulo 3 must be z.")
    print("In the closure column, q:k records at least k incoming factors of q.")
    print()
    print("| p | e | Factorization of p^e+1 | Fixed odd factors | Outside odd factors | Closure |")
    print("|---:|---:|---|---|---|---|")
    for p in REPEATED:
        for e in factor_check.EXPONENTS:
            if p % 3 != 2 or e % 2 == 0:
                factors = factor_check.factor(p**e+1)
                assert prod(q**v for q, v in factors) == p**e+1
                factor_check.display_row(p, e, REPEATED)

    factor_check.display_exclusions(REPEATED)
    print()
    print("| Exact exponent choices | Contradiction |")
    print("|---|---|")
    for choices, target in OVER_SUPPLIES:
        failure, _, _, supply = factor_check.closure(choices, fixed=REPEATED)
        assert failure.startswith(f"{target} requires exponent") and supply[target] > dict(choices)[target]
        print(f"| {choices} | {failure} |")

    print()
    print("| Target | Leaf candidates with valuations |")
    print("|---:|---|")
    for p in (5, *seven.targets):
        leaves = FIVE_LEAVES if p == 5 else seven.targets[p]
        if p in REPEATED:
            leaves = tuple(q for q in leaves if q not in REPEATED)
            text = ", ".join(f"{q}:{seven.valuation(q+1,p)}" for q in leaves)
            print(f"| {p} | {text} |")

    ceilings = mixed.capacity.tail.base.ceil12
    full, maximizing = joint_cases(FIXED, 257, 0)
    assert full == tuple(joint_check.joint(FIXED, 257, 0))
    limited, _ = joint_cases(FIXED, 257, 0, {p: seven.targets[p] for p in (7, 11)})
    assert max(full) < 2 and max(limited) < 2
    assert tuple(map(ceilings, full)) == (1985786263856, 1959480394265, 1969381565626)
    print()
    print("| Estimator | e5=2 | e5=4 | e5≥6 |")
    print("|---|---:|---:|---:|")
    print("| 7 and 11 only | " + " | ".join(map(str, map(ceilings, limited))) + " |")
    print("| All active target groups | " + " | ".join(map(str, map(ceilings, full))) + " |")
    print()
    for budget, paid, spare in maximizing:
        print(f"At e5={budget}, the maximizing relaxation uses square components {paid} and a leaf budget of {spare}.")
    if args.pairs:
        factor_check.display_pairs(REPEATED)


if __name__ == "__main__":
    main()
