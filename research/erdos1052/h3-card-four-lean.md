# A Lean lower bound on the repeated prime count in H3

`Erdos1052H3CardFour.card_ge_four_from_products` proves `4 ≤ S.card`. It takes the two unitary-perfect product identities as hypotheses. For a positive unitary perfect number, the established product formula gives the natural identity. Dividing it by the prime-power factorization of `n` gives the rational weight identity. The theorem also takes `2 ∈ n.primeFactors` as a hypothesis. [Lean source](Erdos1052H3CardFourCore.lean)

The branch assumptions used are the exact characterization of the repeated odd prime support `S`, `3 ∤ n`, `v₂(n) ≡ 0 (mod 8)`, every simple odd prime congruent to 1 modulo 3, `5 ∈ S`, `v₇(n) ≠ 1`, and a repeated prime `z ≥ 257` with `z ≡ 2 (mod 3)`. Given this witness, the other odd-source data can be dropped. The merged reduction in PR #42414 derives the witness from the even-exponent condition using `exists_odd_val_second_source`.

Suppose `S.card ≤ 3`. Then `S ⊆ {5, z, w}` for some `w = 7` or `w ≥ 11`. The argument uses `w = 7` as an extra allowed factor when `S = {5, z}`. Every nonleaf simple prime `p` chooses a simple odd prime `q | p + 1`. This choice is injective because two distinct choices of source for the same `q` would force `q² | n`. Since `q ≥ 13`, the inequality `2q ≤ p + 1` gives `1/p ≤ 13/(25q)`. Thus the total simple reciprocal sum is at most `25/12` times the leaf reciprocal sum.

For a leaf, write `p + 1 = 2^b 5^c z^d w^e`. Finite geometric bounds and the parity of `b + c` in the relevant cases give a shifted reciprocal sum at most `5/36 + 5/1024 + 31/240`. After converting back to `1/p`, the total simple reciprocal sum is at most `440195/718848 < 31/50`. The rational product bound gives a simple weight below `187/100`, using the majorant `((4+x)/(4-x))²` at `x = 31/50`. Multiplying by the bounds for the powers of 2 and the repeated odd primes yields a total weight at most `3211351/1611904 < 2`, contradicting the rational identity.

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

The axiom report for the theorem lists `propext`, `Classical.choice`, and `Quot.sound`. The core imports Mathlib. The result leaves a uniform bound on `v₂(n)` for the remaining H3 cases open.
