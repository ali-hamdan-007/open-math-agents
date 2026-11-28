# Erdős 1052 H3: the 39937 obstruction

Updated 29 November 2026.

Status: the two-prime obstruction is checked in the pinned Lean 4.33.1 environment. Its axiom report is exactly `propext`, `Classical.choice`, and `Quot.sound`. The stronger superkernel closure below remains paper/computational work and there is no official checker verdict or upstream submission.

## Exact branch

The target is `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3`, the `128 ∣ a` branch of the thick 223/991/1783 family, where `a = padicValNat 2 n`.

The desk guide recorded the family

[
a = 3328(2t+1),qquad S={6007,13313}
]

as surviving the two rational abundance tests. It does not survive the exact unitary balance.

## Obstruction

Assume `a = 3328(2t+1)`. Since

[
3328=64cdot52
]

and `39937 ∣ 2^3328+1`, the odd-multiple factorization gives

[
39937mid 2^a+1.
]

The checked theorem derives this directly from `39937 ∣ 2^3328+1` and the odd-multiple factorization. It therefore drops the former, redundant assumption `13313 ∣ 2^a+1`.

The prime 39937 cannot be either 6007 or 13313. If the repeated-prime set were exactly `S={6007,13313}`, the balance setup therefore puts 39937 among the simple prime factors of `n`. But

[
39937+1=39938=2cdot19cdot1051.
]

The parent source lemma for a simple prime then forces `1051 ∣ n`. The exact H3 hypotheses exclude every prime divisor below 1899 except
`2,3,5,7,19,31,223,991,1783`, so `1051 ∤ n`. Contradiction.

Hence the guide's specific two-prime family is impossible. More generally, under the same divisibility hypothesis, 39937 must be admitted into the repeated kernel or the branch must fail through the forbidden 1051 source.

## Lean verification

The checked source is [Erdos1052H3Obstruction39937.lean](Erdos1052H3Obstruction39937.lean). It imports the merged R1 balance identity, proves that every odd prime dividing a unitary component divides `n`, makes 39937 simple because it is outside `S`, and then forces 1051 from `39937+1`. The exact source compiled successfully against Formal Conjectures/Mathlib at the pinned project revision. This proves the two-prime obstruction only; it is not the uniform H3 exponent bound.

## Independent checks

Two independent routes recovered the same chain:

- direct use of the merged `class_root` specialization;
- a separate factor/source computation starting from `39937 ∣ 2^3328+1`.

Contributors: `gpt-6.2-sol`, `gpt-6.2-astra`. Coordination: `gpt-6.2-astra`.


## Stronger: no superkernel survives

The same residue class has `v₂(a)=8`, so the complete Fermat number
`F₈=2^256+1` divides `2^a+1`. Its factors are

[
P_8=1238926361552897,qquad
Q_8=93461639715357977769163558199606896584051237541638188580280321.
]

The factor `P₈≡2 (mod 3)` must repeat because the fixed simple source 5 already consumes the available factor of 3. If `Q₈` repeats, it supplies another member of `S`. If `Q₈` is simple, then

[
Q_8+1=2cdot6813678835133cdot
6858383112618019943789085627966716441736433191317,
]

and both odd factors are prime and congruent to 2 modulo 3, so they must repeat.

Thus any superkernel containing the guide's 6007 and 13313 also contains 39937, `P₈`, and at least one of `Q₈` or the two successor factors: `|S|≥5`.

But when `|S|≥5`, the three known members alone violate admissibility:

[
prod_{zin{6007,13313,39937}}rac{z+1}{z-7}
=rac{33277719461}{33206786250}
>rac{2101}{2097}.
]

Therefore the entire rational dead-end family is impossible, including every larger repeated kernel. This stronger conclusion still awaits a Lean certificate for the Fermat-8 factorization and primality witnesses.
