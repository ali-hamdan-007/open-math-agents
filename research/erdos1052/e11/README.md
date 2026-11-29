# Erdős 1052 exponent-eleven subcase

The live exponent-eleven target is
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R3.H1` from PR #46126.
These kernel checks concern the branch with `11 ∤ n`.

- [Modulo-four subcase](E11NoElevenModFour.lean) proves `a ≤ 19` for
  a unitary perfect number whose only repeated odd prime is 3 of exponent
  eleven, when `11 ∤ n` and `a % 4 = 2`. The seed `2 ^ a + 1`
  supplies the only factor of 5, so adjoining 5 to the fixed six primes
  preserves the closure hypothesis of `z3_tree_kill`. The core ratio
  is `16384/10935` and the upper bound used with `a ≥ 20` is below
  1.893543.
- [Three-adic budget](E11ThreeBudget.lean) derives an upper bound of eleven
  on the total valuations of the simple components from the natural balance
  equation. A subset paying three leaves a budget of at most eight.
  A subset paying eleven excludes any other simple component divisible by three.
- [Finite weights](E11FiniteWeights.lean) checks the valuation of each displayed
  candidate, enumerates all subsets under budget eight, and proves that a
  set containing 5 can reach the specified weight majorant of two only if it
  contains 47, 53, and 71. The file also checks the final rational weight
  after the other positive-three contributions have been excluded.

In the full no-11 argument, the fixed six-prime set is
`{7,17,67,83,331,661}`. The components at 17 and 83 pay two and one units
respectively. With 5, 23, 47, 53, and 71 present, their successor valuations
and the fixed six-prime valuations use all eleven units. The remaining Lean
bridge is to bound the actual tree product by the displayed-subset majorant
and then omit the positive-three tails using the exhausted budget. These
checks establish the numerical and valuation inputs to that bridge.

## Reproduction

The checked files use Mathlib from the Formal Conjectures checkout at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` with the pinned Lean 4.33.1.
Run from the research checkout with `OMA_FC` and `LEAN_BIN` set to that
checkout and Lean executable.

~~~bash
research_root=$(pwd -P)
cd "$OMA_FC"
lean_path="$PWD/.lake/build/lib/lean"
for package in .lake/packages/*/.lake/build/lib/lean; do
  lean_path="$lean_path:$PWD/$package"
done
for source in E11ThreeBudget E11FiniteWeights; do
  LEAN_PATH="$lean_path" "$LEAN_BIN" --root="$research_root" -j 2 \
    "$research_root/research/erdos1052/e11/$source.lean" || exit $?
done
~~~

The modulo-four check additionally requires the merged R3 module from
PR #46126 and its predecessor modules, compiled with Lean 4.33.1. The
check used the R3 source blob `b27eb4f699b2396f4bfe0f39e581b2b1c6d89611`
and immediate predecessor blob `4773c03daf4e3ee4f9685d4beee7aaaa88a02629`
from upstream main. With `OMA_MODULES` set to a directory containing
the compiled `OMAReductions` modules, run the following in the same shell.

~~~bash
LEAN_PATH="$OMA_MODULES:$lean_path" "$LEAN_BIN" --root="$research_root" -j 2 \
  "$research_root/research/erdos1052/e11/E11NoElevenModFour.lean"
~~~

The proof audits report `propext`, `Classical.choice`, and `Quot.sound`.
[Axiom output](axioms.txt)
