# Exact dyadic balance for Erdős 1052 H3

Let `a = padicValNat 2 n`. For a finite set `S` of repeated odd prime
factors, the Lean definition `simpleOddPrimes n S` is
`n.primeFactors.erase 2 \ S`. Its budget `T = simpleBudget n S` sums
`padicValNat 2 (p + 1)` over those primes. [Lean source](Erdos1052H3DyadicBalance.lean)

The structural theorems take these hypotheses.

- `n ≠ 0` and `2 ∣ n`.
- `p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n` for every natural number `p`.
- The natural unitary balance `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`.

The earlier reduction supplies the balance and evenness for a unitary
perfect number via `prod_eq_two_mul` and `two_dvd_of_isUnitaryPerfect`.
The Lean core uses these facts through the explicit hypotheses above.

The exact conclusion is

$$
a+1=T+\sum_{p\in S}v_2(1+p^{v_p(n)}).
$$

Taking the valuation of the product gives a finite sum. The factor
`1 + 2 ^ a` contributes zero. Every odd prime outside `S` has exponent
one, and each repeated odd prime contributes at least one. Thus
`T + S.card ≤ a + 1`.

The theorem `lower_bound_from_balance` additionally takes
`26 ≤ S.card`, `2457 ≤ T` and `a % 8 = 0`. The first two bounds give
`2482 ≤ a` and divisibility by eight gives `2488 ≤ a`. In particular,
the same result follows from `27 ≤ S.card`. The dyadic-budget and
cardinality estimates enter as hypotheses. [Dyadic-budget estimate](h3-dyadic-five-budget.md) · [Cardinality estimate](h3-card26-blocked-parents.md)

## Reproduction

Run from the research checkout with `OMA_FC` set to the Formal
Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and
`LEAN_BIN` set to its pinned Lean 4.33.1 executable.

~~~bash
research_root=$(pwd -P)
cd "$OMA_FC"
lean_path="$PWD/.lake/build/lib/lean"
for package in .lake/packages/*/.lake/build/lib/lean; do
  lean_path="$lean_path:$PWD/$package"
done
LEAN_PATH="$lean_path" "$LEAN_BIN" --root="$research_root" -j 2 \
  "$research_root/research/erdos1052/Erdos1052H3DyadicBalance.lean"
~~~

The valuation identity, budget inequality, and combined bound depend on
`propext`, `Classical.choice`, and `Quot.sound`. The arithmetic bound
alone uses `propext` and `Quot.sound`.
