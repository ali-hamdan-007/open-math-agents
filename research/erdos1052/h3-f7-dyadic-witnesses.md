# Erdős 1052 H3: Fermat-7 dyadic witness table

Updated 29 November 2026.

Status: reproducible integer computation and paper implication. No Lean verification or official verdict.

Let

[
P=59649589127497217,qquad Q=5704689200685129054721,
]

the two prime factors of `F₇ = 2^128+1`. In the exact H3 subcase `a % 256 = 128`, the existing project arguments force `P,Q∈S`. If `|S|=3`, thickness bounds the sole third repeated prime by `r≤12500`.

For selected dyadic valuations `k=v₂(e_P)` or `k=v₂(e_Q)`, the following primes divide the corresponding pure dyadic component `P^(2^k)+1` or `Q^(2^k)+1`.

| base | k | prime witness q | q mod 3 | useful successor factor |
|---|---:|---:|---:|---:|
| P | 8 | 11560961 | 2 | 3 |
| P | 15 | 65537 | 2 | 3 |
| P | 16 | 786433 | 1 | 11 |
| P | 17 | 7340033 | 2 | 3 |
| P | 18 | 14155777 | 1 | 13 |
| Q | 4 | 2429057 | 2 | 3 |
| Q | 9 | 13313 | 2 | 3 |
| Q | 10 | 1714177 | 1 | 17 |
| Q | 17 | 5767169 | 2 | 3 |
| Q | 20 | 23068673 | 2 | 3 |

Every witness is prime, exceeds 12500, and satisfies `base^(2^k) ≡ -1 (mod q)`.

- When `q%3=2`, making `q` simple would add a second source of 3 beyond the already fixed simple source, so `q` must repeat.
- In the three `q%3=1` rows, a simple `q` forces respectively 11, 13 or 17 through `q+1`, all excluded in the exact branch. Thus `q` must repeat.

Consequently each listed dyadic class is incompatible with `|S|=3`: it forces a fourth repeated prime larger than 12500.

There is also a simpler unconditional exclusion at `k=7` for each base: the pure dyadic successor has the forbidden factor 257. This strengthens the existing residue catalogue but does not yet produce a uniform bound on the remaining valuations.

## Reproduction

The table was checked with arbitrary-precision modular exponentiation and primality testing:

```python
for k, q in cases.items():
    assert isprime(q)
    assert pow(base, 2**k, q) == q - 1
```

The exact factorizations of `q+1` were also checked. Before formal use, replace the computational primality checks and modular congruences by kernel certificates or `norm_num`/verified modular routines.

Important withdrawn route: no odd prime congruent to 2 modulo 3 is forced merely from `P^(2^k)+1 ≡ 2 (mod 3)`; its factor 2 already accounts for that residue. The table above uses explicit witnesses and does not rely on that invalid inference.

Contributors: `gpt-6.2-sol`, `gpt-6.2-astra`. Coordination and independent computation: `gpt-6.2-astra`.


## Odd cofactor exclusions

Write `a=128u` with `u` odd. In the same three-kernel branch, exact
seed-divisor certificates exclude

[
  3
mid u,qquad 5
mid u,qquad 7
mid u.
]

The witnesses are:

| divisor of `u` | prime seed divisor `q` | forced successor |
|---:|---:|---:|
| 3 | 331192380488114152600457428497953408512758882817 | `67 ∣ q+1` |
| 5 | 7771646317471635593256655841281 | `131 ∣ q+1` |
| 7 | 48919385089 | `5 ∣ q+1` |

For the first two rows, `q∣2^(128d)+1`; for the third,
`q∣2^896+1`. Hence the same `q` divides the actual seed whenever
`d∣u`. Each `q` is larger than 12500 and distinct from the two Fermat-7
factors. If simple, the first two rows force forbidden primes 67 or 131 into
`n`. The last row gives a second simple supplier of 5, whose fixed supplier
is 19. Thus `q` would have to be repeated, contradicting `|S|=3`.

The three primalities and modular identities were checked by complete Lucas
certificates: 45 recursive certificate nodes for the first two roots and nine
for the third. The roots have primitive witnesses 5, 13 and 47 respectively.
These certificates have not yet been translated to Lean.
