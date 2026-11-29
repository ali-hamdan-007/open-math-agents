# Erdős 1052 exponent-eleven branch without 11

Lean 4.33.1 checks `Erdos1052E11.noEleven` against the exact merged
reduction in PR #46126. [Lean source](E11NoElevenFull.lean)

~~~lean
theorem noEleven {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11) (h11 : ¬ 11 ∣ n)
    (h5n : 5 ∣ n) (h23n : 23 ∣ n) :
    padicValNat 2 n ≤ 19
~~~

This covers the `11 ∤ n` case of
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R3.H1`. Its forced prime set
supplies `5 ∣ n`, and its `11 ∣ n ∨ 23 ∣ n` hypothesis supplies `23 ∣ n`.
The case with `11 ∣ n` remains separate.

- [Modulo-four subcase](E11NoElevenModFour.lean) proves the bound under
  `a % 4 = 2` directly, since the seed `2 ^ a + 1` supplies 5.
- [Three-adic budget](E11ThreeBudget.lean) derives a total budget of at
  most eleven from the natural unitary balance, and excludes other
  positive-three sources when a subset pays it in full.
- [Tree bound](E11TreePositive.lean) uses the R3 weights and keeps
  the positive-three leaves as a finite product.
- [Finite weights](E11FiniteWeights.lean) enumerates the displayed
  subsets under budget eight and checks the final rational comparison.

The fixed six-prime set is `{7,17,67,83,331,661}`. Its successors pay
three units. The tree bound and finite subset check force 47, 53, and 71
in the remaining support. Together with 5 and 23, they pay the other
eight units. Every positive-three leaf outside the fixed six-prime set
then belongs to `{5,23,47,53,71}`. Its product, together with the
fixed and Mersenne factors, has upper bound
`67818976712851456/34035056823152385 < 2`.

## Residue exclusions in the 11-present case

The exact H1 forbidden-divisor list admits every multiple of 128.
Every such exponent is even and zero modulo four, so adding the
modulo-four exclusion and a restriction applying only to odd multiples
of three still leaves an unbounded progression of exponents.
[Lean proof](E11Residues.lean)

## Reproduction

Use Lean 4.33.1 and the Mathlib cache for Formal Conjectures revision
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Set `OMA_FC` to that
checkout, `LEAN_BIN` to its pinned executable, and `OMA_MODULES`
to a directory containing the compiled `OMAReductions` modules.
The check used the R3 source blob
`b27eb4f699b2396f4bfe0f39e581b2b1c6d89611` and immediate predecessor
blob `4773c03daf4e3ee4f9685d4beee7aaaa88a02629` from upstream main.
Run from the research checkout.

~~~bash
research_root=$(pwd -P)
proof_root="$research_root/research/erdos1052/e11"
proof_build=$(mktemp -d)
cd "$OMA_FC"
lean_path="$PWD/.lake/build/lib/lean"
for package in .lake/packages/*/.lake/build/lib/lean; do
  lean_path="$lean_path:$PWD/$package"
done
export LEAN_PATH="$proof_build:$OMA_MODULES:$lean_path"
for source in E11Residues E11ThreeBudget E11FiniteWeights E11NoElevenModFour E11TreePositive E11NoElevenFull; do
  "$LEAN_BIN" --root="$proof_root" -j 2 -o "$proof_build/$source.olean" \
    "$proof_root/$source.lean" || exit $?
done
~~~

The audits report only `propext`, `Classical.choice`, and `Quot.sound`.
[Axiom output](axioms.txt)
