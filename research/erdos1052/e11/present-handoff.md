# Exponent eleven with 11 present

The handoff uses Lean 4.33.1 and real merged R3 reduction #46126. R3 is
blob `b27eb4f699b2396f4bfe0f39e581b2b1c6d89611`, compiled in
`OMAReductions/` in this directory. No public repository was changed by
this work.

## Checked results

- `E11Residues.lean` checks that every multiple of 128 satisfies the
  exact H1 forbidden-divisor list. It also satisfies the proposed
  modulo-four restriction and makes the odd-three restriction
  vacuous. The residue conditions alone leave arbitrarily large
  exponents. The source and axiom output are in the research
  repository's `research/erdos1052/e11` package.
- `E11WeightedPath.lean` checks the weighted product inequality for
  a finite set with positive vertex weights, a strictly descending
  child map, and at most one parent per vertex. The axiom audit in
  `weighted-path.log` reports `propext`, `Classical.choice`, and
  `Quot.sound`.

## Exact arithmetic certificate

Run `python3 verify_e11_weighted.py` in this directory. It uses
`Fraction` throughout the comparisons and rounds each table entry
upward to a multiple of 1/10^9. The decimal output is for display.
The checker uses a weight of (1+1/p) divided by (1009/1000) raised
to the three-adic cost of p+1. The cost is zero at 5 and 11 because
the valuation budget already accounts for them.

| Case tested | Budget | Table entries | Upper bound |
| --- | ---: | ---: | ---: |
| Exponent two modulo four | 6 | 43 | 1.990903462230 |
| 19 and 23 absent | 6 | 79 | 1.971839095692 |
| 19 and 31 absent | 6 | 81 | 1.952379976074 |
| 23 and 31 absent | 6 | 87 | 1.996554253555 |
| Odd multiple of three and 19 absent | 4 | 517 | 1.998852407773 |

For a table vertex q, admissible parents within the cutoff are checked.
Above the cutoff the unweighted bound B(max(cut+1,2q-1)) applies.
Taking the minimum of the table and the universal cap
B(q)/(1009/1000)^cost(q) makes three-divisible roots at q≥224 contribute
at most one. The roots below this cutoff and divisible by three at
q+1 are among 5, 11, 23, 47, 53, 71, 107 and 191. The Mersenne-root
estimate from the ancestor of the merged reduction bounds the other
roots by the weights at 31 and 127 and a 2048/2047 tail. The original
independently audited calculation is in `verify_e11_with_eleven.py`.

## First unchecked bridge and build order

The pure weighted path lemma has been checked. The real-R3 bridge
`weighted_r3` and the exact valuation budget had no output when the
checks were interrupted for handoff. The residue check is complete.
The three requested 11-present restrictions have no completed
Lean proof at this checkpoint.

Run these checks in dependency order from the workspace root using the
pinned runner in this directory.

1. `bash e11-research/check-e11.sh E11PresentBudget` checks the exact
   merged balance and its 2- and 3-adic consequences. Its statements
   give a≥15, residual cost at most six, at most four for a%6=3,
   and the direct 19 divisibility when a%18=9.
2. `bash e11-research/check-e11.sh E11WeightedR3` checks the graph
   bridge from the ancestor's `facts` and `exists_child`, along with
   transfer of the budget through the weighted product.
3. `bash e11-research/check-e11.sh E11RootBounds` checks the
   finite root list and high-root cap. The last step of the draft
   uses a `positivity [hβ 31, hβ 127]` expression that may need to be
   replaced with explicit `mul_nonneg` arguments.
4. `bash e11-research/check-e11.sh E11ChainEnvelope` checks the
   finite parent and analytic tail interface.
5. `bash e11-research/check-e11.sh E11PresentCase` checks the
   adapter from the stripped real R3 equation to that interface.
   The wrapper still needs the specific closure and budget facts
   for the fixed six primes and, in the modulo-four case, fixed
   six plus 5. The latter closure argument is already present in
   the checked `E11NoElevenModFour.lean` before its 11-absence
   premise is used.

After the bridge checks, translate each Python table into a Lean lookup
and prove the finite comparisons using kernel evaluation or individual
rational inequalities. Bounds for parents above the cutoff follow
from the analytic tail and require no unbounded search. This is the
remaining certificate obligation for deriving the three restrictions.
