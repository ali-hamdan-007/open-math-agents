# Cardinality bounds on the live Erdős 1052 H3 branch

The Lean interface expresses conclusions that use the entire H3 antecedent of PR #42414. Specializing its unitary-perfect predicate to `Erdos1052.IsUnitaryPerfect` recovers the live target. The theorem `h3_of_card_bounds` takes the sufficient bounds `26 ≤ S.card` and `S.card ≤ 7` under that same antecedent and supplies `A = 0`. The current independently audited computational lower bound is stronger, `27 ≤ S.card`. The generic theorem `onLiveH3_of_card_bounds` accepts any strict gap between the upper and lower bounds. [Lean source](Erdos1052H3CardinalityInterface.lean)

The two existing paper bounds concern disjoint branches. The lower bound from the source-balance sieve applies to the live target `R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R2.H3`. The upper bound of seven continues the full-balance analysis of `R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3`. That branch assumes `3 ∣ n` and an admissible repeated support. The live target assumes `¬ 3 ∣ n` and `5 ∈ S`. The checked lemma `not_admissible_of_five_mem` shows that the latter condition already violates the required lower bound of 128 on every repeated prime. The fixed simple chains of the upper-bound proof also use 3 and 5 as simple primes. [Source-balance lower bound](h3-card24-source-balance.md) · [Full-balance upper branch](h3-full-balance-card-ten.md) · [Seven-prime refinement](h3-card-eight-exclusion.md)

## Two conclusions needed on the same antecedent

Using `OnLiveH3` from the interface, the required conclusions have the following types.

~~~lean
OnLiveH3 Erdos1052.IsUnitaryPerfect (fun _ S => 27 ≤ S.card)
OnLiveH3 Erdos1052.IsUnitaryPerfect (fun _ S => S.card ≤ 7)
~~~

1. **Live source-balance lower bound.** Translate the ordered-prefix sieve into a checked lemma. The graph step must cover all simple odd primes by chains ending at leaves whose odd successor factors belong to `S`. The valuation step must bound the combined charges to a repeated prime from selected simple leaves and repeated components by its exponent in `n`. These feed the complete unbounded-tail and finite-prefix certificates for support sizes up to 26. The local Lean files already prove unique simple suppliers, the reciprocal bound along an explicit chain, and the exact 5-adic balance.
2. **Live upper bound.** Prove a new estimate on the same branch. Its chain or source-balance arguments must work with 5 repeated, with 3 absent, and without the reciprocal-mass ceiling from admissibility. For the contradiction with the lower bound of 26, a live upper bound of 25 would already suffice.

## Lean check

Run from the research checkout with `OMA_FC` set to the Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and `LEAN_BIN` set to its pinned Lean 4.33.1 executable.

~~~bash
research_root=$(pwd -P)
cd "$OMA_FC"
lean_path="$PWD/.lake/build/lib/lean"
for package in .lake/packages/*/.lake/build/lib/lean; do
  lean_path="$lean_path:$PWD/$package"
done
LEAN_PATH="$lean_path" "$LEAN_BIN" --root="$research_root" -j 2 \
  "$research_root/research/erdos1052/Erdos1052H3CardinalityInterface.lean"
~~~

The three theorem audits list `propext`, `Classical.choice`, and `Quot.sound`. A separate statement guard checks definitional equality with the H3 formula extracted from the live brief. The exact parent module object was unavailable locally, so the check uses the extracted statement with the same parameter for unitary perfection.
