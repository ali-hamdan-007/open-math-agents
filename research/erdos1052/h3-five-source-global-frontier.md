# Erdős 1052 H3: the five-source and global-weight frontier

## Status

This note concerns the exact live step

`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R2.H3`.

Lean verifies the exact 5-adic balance, the residue classifications, and the
one-factor or two-factor divisibility alternative. The remaining results below
are paper arguments with independently reproduced finite calculations. The
uniform upper bound on `a = padicValNat 2 n` remains open. [Lean verification](h3-five-adic-balance-lean.md)

Write `S` for the repeated odd prime factors of a unitary-perfect number `n`,
`a = v₂(n)`, and `e_p = v_p(n)`. In this branch, `3 ∤ n`, `8 ∣ a`, `5 ∈ S`,
`e_7 ≠ 1`, and there is a distinguished `z ∈ S` with
`z ≡ 2 (mod 3)` and `z ≥ 257`.

## Exact 5-adic balance

Taking the 5-adic valuation of

`(1 + 2^a) ∏_{p odd, p|n} (1 + p^e_p) = 2n`

gives

`e_5 = ∑_{q ∈ (primeFactors n \ {2,5})} v_5(1 + q^e_q)`.

Indeed, `2^a + 1 ≡ 2 (mod 5)` because `4 ∣ a`, while
`5^e_5 + 1 ≡ 1 (mod 5)`. Also `e_5` is even and at least two. Therefore
either one component supplies `5²`, or at least two distinct components supply
a factor of `5`.

For a prime `q ≠ 5`, a component supplies a factor of 5 exactly when

- `q ≡ 4 (mod 5)` and `e_q` is odd; or
- `q ≡ 2 or 3 (mod 5)` and `e_q ≡ 2 (mod 4)`.

It supplies `5²` exactly when it supplies 5 and either `5 ∣ e_q` or
`q ≡ 7, 18, or 24 (mod 25)`. In particular a simple 5-supplier is
`19 (mod 30)` and is at least 19; a simple 25-supplier is `49 (mod 150)`
and is at least 199.

## A global reciprocal obstruction

Put `U = S \ {5,z}` and

`D = ∏_{w∈U} w/(w-1)`.

Then every genuine instance of the exact H3 branch satisfies

`D > 6/5`, and hence `∑_{w∈U} 1/w > 1/6`.

Here is the weight argument. Every odd prime factor outside `S` is simple and
is `1 (mod 3)`. For a non-leaf simple prime `p`, choose a simple prime
`q | p+1` outside `{2} ∪ S`. The exact unitary balance makes this choice
injective: if the same simple `q` divided two different components, then
`q² | σ*(n) = 2n`, contradicting `v_q(n)=1`. Since `q ≥ 13` and
`p ≥ 2q-1`,

`1/p ≤ (13/25)(1/q)`.

If `W` is the reciprocal mass of all simple odd prime factors and `L` is the
mass of leaf primes, this gives `W ≤ (25/12)L`.

A leaf has

`p+1 = 2^i 5^j z^k ∏_{w∈U} w^l_w`, with `i ≥ 1`.

The congruence `p ≡ 1 (mod 3)` selects one parity of the exponents of bases
that are `2 (mod 3)`. For each fixed exponent vector on `U`, the geometric
mass in the `2,5,z` variables is at most

`X = 55/72 + 5/1024`.

Summing the `U` exponents multiplies by `D`. The denominators 2, 8, and 50
must be removed because they give `p = 1,7,49`; the first is not prime, the
second is excluded as simple, and the third is composite. Thus, with
`T = ∑_leaf 1/(p+1)`,

`T ≤ XD - 5/8 - 1/50`.

If `D ≤ 6/5`, then `T < 39/140`, hence

`W ≤ (25/12)(14/13)T < 5/8`.

The finite-product inequality gives
`∏_simple p (1+1/p) < exp(5/8) < 15/8`. Also

`∏_{w∈U}(1+1/w²) ≤ 1 + (D-1)/8 ≤ 41/40`,

because `(w-1)/w² ≤ 1/8` for `w ≥ 7`. Together with the components at
`2,5,z`, the remaining product is below `16/15`; the total unitary abundancy
is therefore strictly below 2, a contradiction.

Finally, `1 - 1/D ≤ ∑_{w∈U}1/w`, so `D > 6/5` gives the reciprocal form.

## Four or fewer repeated odd primes are impossible

The global obstruction already rules out `|S| ≤ 3`. If `|S| = 4`, write
`U={w,u}` with `w<u`. The inequality `D>6/5` forces

`(w-6)(u-6) < 30`,

so `w=7` and `u ∈ {11,13,17,19,23,29,31}`. The exact geometric leaf
calculation groups these into six rational cases. Besides removing denominators
2, 8, and 50, it removes 56 (`p=55`), the repeated primes at denominators
14 or 20 when applicable, and a short list of composite leaves in the
`{7,11}` case. Every case has `T < 39/140`. The simple-prime product is below
the exact exponential majorant used by the verifier, and the four repeated
components contribute at most

`(1+2^-16)(26/25)(50/49)(122/121)(1+1/257²)`.

The resulting upper bound is

`13554285923859638425 / 6780274711726129152 < 2`.

Therefore the exact H3 branch requires

`|S| ≥ 5`.

The accompanying script reproduces all six exact-fraction cases.

## Why finite local congruence searches cannot finish H3

Removing only the hypothesis that `n` is unitary perfect leaves unbounded
families satisfying every displayed auxiliary premise. A small explicit family is

`n_k = 2^(8(1+514k)) · 5² · 13 · 257² · 4111`, for `k ≥ 1`.

Here `S={5,257}`, `257²+1 = 2·5²·1321`, and `4111+1=16·257`.
Moreover `v_257(2^a+1)=1`. The family satisfies the source, parity, Fermat,
propagation, and 5-adic conditions but fails the full balance.

More generally, CRT and Dirichlet constructions can make all stated auxiliary
premises and the exact prime-adic balance equations hold at any preselected
finite set of primes while keeping `a` unbounded. Thus a successful upper-bound
argument must use a global consequence of unitary perfection, or primes chosen
adaptively from `n`; no fixed finite list of local valuation checks can suffice.

## Next question

Use `D>6/5`, `|S|≥5`, and the exact 5-adic supplier identity to obtain a
uniform bound on either `|S|`, `e_5`, or the number of simple primes not feeding
the repeated core. Any uniform bound on the total number of prime factors closes
the target through the merged fixed-rank finiteness theorem.
