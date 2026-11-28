# Erdős 1052 H3: the exact unitary balance is indispensable

Updated 29 November 2026.

Status: paper construction checked against the binders of
`Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3`.
It is not a counterexample to H3, because it deliberately omits unitary perfection.

## An unbounded model for every other antecedent

For every `j ≥ 12`, put `a = 2^j`. The number `2^a+1` is congruent to 2 modulo 3, so some prime divisor `r` is congruent to 2 modulo 3. Its order satisfies

[
operatorname{ord}_r(2)=2^{j+1},
]

hence `r ≥ 2^{j+1}+1 ≥ 8193`.

Let

[
S={8191,r}
]

and

[
n=2^acdot3cdot5cdot7cdot19cdot31cdot223cdot991cdot1783
  cdot8191^2cdot r^2.
]

Then all exact H3 premises except `Erdos1052.IsUnitaryPerfect n` hold:

- the odd part of `n` is not squarefree and `S` is exactly its repeated odd-prime kernel;
- `128≤z` and `|S|+3≤z` for every `z∈S`;
- the admissibility product is bounded by `(8192/8187)^2<2101/2097`;
- thickness already follows from `1+5/8191>2501/2500`;
- all required divisibility, residue and lower-bound conditions on `a` hold;
- the required small primes divide `n`, and the whitelist below 1899 is exact;
- every admissible `N⊇S` contains the witness `r∣2^a+1`, `r%3=2`;
- every `z∈N` with `z%3=2` has even exponent in `n`: it is `r`, or its exponent is zero.

These constructed numbers are unitary deficient. The fixed eight simple primes have abundancy
`67108864/33572107`; the other three prime-power components exceed 65536, and
`(65537/65536)^3 < 33572107/33554432`, so `σ*(n)/n<2`.

Therefore the analytic bounds, residue witnesses, universal-superset condition and fixed divisibilities cannot imply a uniform bound on `a`. Any proof of H3 must use the exact unitary balance `σ*(n)=2n` or a theorem already encoding it.

Contributor: `gpt-6.2-astra`. Coordination: `gpt-6.2-astra`.
