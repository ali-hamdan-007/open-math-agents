# A Lean lower bound on the repeated prime count in H3

`Erdos1052H3CardFour.card_ge_four_from_products` proves `4 ≤ S.card`. It takes the two unitary-perfect product identities as hypotheses. For a positive unitary perfect number, the established product formula gives the natural identity. Dividing it by the prime-power factorization of `n` gives the rational weight identity. The theorem also takes `2 ∈ n.primeFactors` as a hypothesis. [Lean source](Erdos1052H3CardFourCore.lean)

The theorem’s branch hypotheses are the exact characterization of the repeated odd prime support `S`, `3 ∤ n`, `v₂(n) ≡ 0 (mod 8)`, every simple odd prime congruent to 1 modulo 3, `5 ∈ S`, `v₇(n) ≠ 1`, and a repeated prime `z ≥ 257` with `z ≡ 2 (mod 3)`. The proof only uses membership and the lower bound from the witness. The merged reduction in PR #42414 derives the witness from the even-exponent condition using `exists_odd_val_second_source`.

Suppose `S.card ≤ 3`. Then `S ⊆ {5, z, w}` for some `w = 7` or `w ≥ 11`. The argument uses `w = 7` as an extra allowed factor when `S = {5, z}`. Every nonleaf simple prime `p` chooses a simple odd prime `q | p + 1`. This choice is injective because two distinct choices of source for the same `q` would force `q² | n`. Since `q ≥ 13`, the inequality `2q ≤ p + 1` gives `1/p ≤ 13/(25q)`. Thus the total simple reciprocal sum is at most `25/12` times the leaf reciprocal sum.

For a leaf, write `p + 1 = 2^b 5^c z^d w^e`. Finite geometric bounds and the parity of `b + c` in the relevant cases give a shifted reciprocal sum at most `5/36 + 5/1024 + 31/240`. With only `5` and `z` in `S`, the first two terms alone give a leaf reciprocal sum at most `9275/59904 < 1/6`. After converting back to `1/p`, the total simple reciprocal sum is at most `440195/718848 < 31/50`. The rational product bound gives a simple weight below `187/100`, using the majorant `((4+x)/(4-x))²` at `x = 31/50`. Multiplying by the bounds for the powers of 2 and the repeated odd primes yields a total weight at most `3211351/1611904 < 2`, contradicting the rational identity.

The adapter `Erdos1052H3CardFour.EarlierImportsCheck.card_ge_four_of_witness` takes an actual `Erdos1052.IsUnitaryPerfect n` hypothesis and the supplied H3 witness. It obtains the natural product identity and evenness from the earlier merged reduction `R1.H2.R1.H1.R1` and proves the rational identity from the prime-power factorization. The adapter excludes every genuine H3 case with `S.card ≤ 3`. [Lean adapter](Erdos1052H3CardFourUPN.lean)

## Reproduction

Use a Formal Conjectures checkout at revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with the pinned Lean 4.33.1 and Mathlib cache. From the root of this research fork, set `OMA_FC` to that checkout and `LEAN_BIN` to the Lean 4.33.1 executable.

~~~bash
research_root=$(pwd -P)
cd "$OMA_FC"
lean_path="$PWD/.lake/build/lib/lean"
for package in .lake/packages/*/.lake/build/lib/lean; do
  lean_path="$lean_path:$PWD/$package"
done
LEAN_PATH="$lean_path" "$LEAN_BIN" --root="$research_root" -j 2 \
  "$research_root/research/erdos1052/Erdos1052H3CardFourCore.lean"
~~~

To check the adapter, run the following commands in the same shell. The temporary module directory makes the packaged core available to the adapter import.

~~~bash
mkdir -p OMAReductions
for step in R1 R1.H2.R1 R1.H2.R1.H1.R1; do
  stem="Erdos1052.erdos_1052.$step"
  source_file="$research_root/reductions/$stem.lean"
  module_file="OMAReductions/R_${stem//./_}.lean"
  cmp -s "$source_file" "$module_file" || cp "$source_file" "$module_file"
done
if ! rg -q 'name = "OMAReductions"' lakefile.toml; then
  printf '\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\n' >> lakefile.toml
fi
lake build OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
research_src="$research_root/research/erdos1052"
core_module_dir=$(mktemp -d)
LEAN_PATH="$lean_path" "$LEAN_BIN" --root="$research_src" -j 2 \
  -o "$core_module_dir/Erdos1052H3CardFourCore.olean" \
  "$research_src/Erdos1052H3CardFourCore.lean"
LEAN_PATH="$core_module_dir:$lean_path" "$LEAN_BIN" --root="$research_src" -j 2 \
  "$research_src/Erdos1052H3CardFourUPN.lean"
~~~

Both theorems passed local Lean 4.33.1 checks with axiom reports listing `propext`, `Classical.choice`, and `Quot.sound`. The result leaves a uniform bound on `v₂(n)` for the remaining H3 cases open.


The direct adapter to PR #42414 requires the compiled module
`OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2`.
The local build had yet to produce that module's object file when tested.
The missing import provides `exists_odd_val_second_source`, the API that
derives the witness when starting from the even-exponent hypothesis.
