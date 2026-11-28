"""Bound the abundancy in each possible least-prime region when mass <=1/4."""
from math import prod
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path


# Reuse the exact 100000-cutoff chain bound documented with its checker.
spec = spec_from_file_location('simple_chains', Path(__file__).with_name('verify-h3-simple-chains.py'))
chains = module_from_spec(spec)
spec.loader.exec_module(chains)
F = chains.F
exponential_upper_bound = chains.exp_upper
fixed_prime_weight = chains.fixed_prime_weight
primes_from = chains.primes_from


MASS = F(1, 4)
LAST = 89


def refined_weight(fixed):
    weight, all_mass = fixed_prime_weight(fixed)
    # For a possible parent p>=m the whole tail from p is <=2/(m-1).
    # Skipping the multiplier 2 means the next multiplier is >=8.
    if 31 not in fixed:
        original_tail = F(2, 60)
        tail_via_61 = F(1, 61) + F(2, 486)  # 121 is composite
        tail_omitting_61 = F(2, 246)
        weight -= original_tail - max(tail_via_61, tail_omitting_61)
    if 19 not in fixed:
        original_tail = F(2, 36)
        tail_via_73 = F(1, 73) + F(2, 582)  # 145 is composite
        tail_omitting_73 = F(2, 294)
        tail_via_37 = F(1, 37) + max(tail_via_73, tail_omitting_73)
        tail_omitting_37 = F(2, 150)
        weight -= original_tail - max(tail_via_37, tail_omitting_37)
    return weight, all_mass


def bound(fixed, start):
    core_primes = (5, *fixed)
    old_weight, all_mass = refined_weight(fixed)
    signed_mass = prod(F(p, p - (1 if p % 3 == 1 else -1)) for p in core_primes)
    max_parity = (all_mass + signed_mass / 3) / 2
    residual_mass = MASS - sum(F(1, p) for p in fixed)
    log_product = (1 + F(1, 2 * (start - 1))) * residual_mass
    assert 0 <= log_product < 1
    new_product = exponential_upper_bound(log_product)
    min_d = 2 * min(257, start)
    chain_per_denominator = F(min_d, min_d - 1) + F(min_d, min_d - 2)
    weight = old_weight + chain_per_denominator * max_parity * (F(257, 256) * new_product - 1)
    assert 0 <= weight < 1
    max_ratio = F(start - 1, start * start)
    core = (1 + F(1, 2**16)) * (1 + F(1, 257**2))
    core *= prod(1 + F(1, p*p) for p in core_primes)
    core *= 1 + max_ratio * (new_product - 1)
    return core * exponential_upper_bound(weight)


def main():
    regions = []
    for prime in primes_from(7):
        if prime >= LAST:
            break
        regions.append(((prime,), bound((prime,), next(primes_from(prime + 1)))))
    regions.append(((), bound((), LAST)))
    assert all(value < 2 for _, value in regions)
    (fixed, value) = max(regions, key=lambda row: row[1])
    ceiling = -(-value.numerator * 10**12 // value.denominator)
    print(f'{len(regions)} regions; max at {fixed or "all primes at least 89"}; abundancy <= {ceiling}/10^12 < 2')


if __name__ == '__main__':
    main()
