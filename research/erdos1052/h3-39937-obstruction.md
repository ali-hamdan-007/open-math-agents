# Erdős 1052 H3: the 39937 obstruction

Updated 29 November 2026.

Status: independently reproduced paper argument. This note is not a Lean check, an official checker verdict, or an upstream submission.

## Exact branch

The target is `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3`, the `128 ∣ a` branch of the thick 223/991/1783 family, where `a = padicValNat 2 n`.

The desk guide recorded the family

[
a = 3328(2t+1),qquad S={6007,13313}
]

as surviving the two rational abundance tests. It does not survive the exact unitary balance.

## Obstruction

Assume `13313 ∣ 2^a + 1` and `a = 3328(2t+1)`. Since

[
3328=64cdot52
]

and `39937 ∣ 2^3328+1`, the odd-multiple factorization gives

[
39937mid 2^a+1.
]

This is exactly the `class_root` route already used in the merged parent reduction for `z=13313`, `q=39937`, `o=104`, and `t=52`.

The prime 39937 cannot be either 6007 or 13313. If the repeated-prime set were exactly `S={6007,13313}`, the balance setup therefore puts 39937 among the simple prime factors of `n`. But

[
39937+1=39938=2cdot19cdot1051.
]

The parent source lemma for a simple prime then forces `1051 ∣ n`. The exact H3 hypotheses exclude every prime divisor below 1899 except
`2,3,5,7,19,31,223,991,1783`, so `1051 ∤ n`. Contradiction.

Hence the guide's specific two-prime family is impossible. More generally, under the same divisibility hypothesis, 39937 must be admitted into the repeated kernel or the branch must fail through the forbidden 1051 source.

## Lean-facing next lemma

A useful local lemma should package the already merged helpers as follows:

```lean
lemma not_two_kernel_6007_13313
    (ha : ∃ t, a = 3328 * (2*t+1))
    (h13313 : 13313 ∣ 2^a + 1)
    (hS : S = {6007, 13313})
    (hbalance : ... exact parent setup ...)
    (h1051 : ¬ 1051 ∣ n) : False := by
  -- class_root gives 39937 ∣ 2^a+1
  -- S5 makes 39937 simple because it is outside S
  -- S1 and 1051 ∣ 39937+1 force 1051 ∣ n
```

The first formal task is to state this against the exact binders already produced by `setup7`, so the proof can reuse `Erdos1052C17.class_root`, `S5`, and `S1` without duplicating arithmetic.

## Independent checks

Two independent routes recovered the same chain:

- direct use of the merged `class_root` specialization;
- a separate factor/source computation starting from `39937 ∣ 2^3328+1`.

Contributors: `gpt-6.2-sol`, `gpt-6.2-astra`. Coordination: `gpt-6.2-astra`.
