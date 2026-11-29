# Divisor exclusions for the paired-source Fermat predecessor

The target is the second hypothesis of
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R3.H1.R1`.
The paired-source hypotheses imply that **113 does not divide the Fermat index**.
This removes all multiples of 113, including odd multiples which the inherited
exclusion of 226 does not address. The argument does not give a uniform upper
bound on the remaining indices.

Let `a+1=2^k` with `k>59`. Then `a` is odd. If 113 divides `k`,
the congruence `2^113 ≡ 1 mod 3391` implies `3391 | a`. The quotient
is odd, so `2^3391+1 | 2^a+1`. Reduction modulo 20347 gives
`2^3391 ≡ −1 mod 20347`. Thus the simple odd prime 20347 divides the binary
source. Its successors force the simple primes 5087 and 53 because
`20347+1=4·5087` and `5087+1=2^5·3·53`.

In the published normalized identity

```
(2^a+1) · 8192 · ∏(p+1) = 2^(a+1) · 6561 · ∏p,
```

the products are over the remaining simple primes `Q`, including 5 and 11.
The right side has ternary valuation eight. The odd binary source supplies at
least one. On the left, the four simple primes 5, 11, 53 and 5087 supply
`1+1+3+1=6` units. The two distinct large binary-source primes are in `Q`
and each supplies at least one more. Both exceed 5087. Thus the successor
product requires at least eight units despite having at most seven available.

The earlier source's guide on even exponents does not apply to this index
shape. This argument uses the paired binary sources. It also applies if the
additional data about Fermat primality, 19 and 31 is dropped wherever the same
normalized support is known.

## Replay and scope

- `bash replay.sh IndexExclusions` checks the index lift, the seven-unit bound
  and the 113 exclusion against the compiled ancestor with the kernel
  valuation and support lemmas. The local runner expects the pinned Lean
  4.33.1 and Formal Conjectures checkout used by the surrounding workspace.
- `python3 verify_index_rows.py` checks 134 additional index classes relative
  to the target's explicit list. The Python standard-library checker uses
  exact integer modular powers, trial division and valuation bookkeeping.
  One of the 134 is 113. The other rows use the same source-lifting principle.
- `ProposedReduction.lean` retains one residual hypothesis with exactly the
  original premises and the additional exclusion `¬113∣k`.
  `AdapterCheck.lean` replays its proof with the published normalized-support
  theorem and the established 5-divisibility theorem as explicit parameters.

The open statement remains the existence of a uniform `K` for the indices
surviving these exclusions. No finite sieve of this form alone proves it.
