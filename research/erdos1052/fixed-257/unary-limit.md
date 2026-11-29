# A single infinite chain in the fixed-exponent limit

Let the odd primes `q(j)` increase strictly, with `q(j+1)+1 = 2^u(j) q(j)` and all shifts positive. The partial Euler products over `q(1), ..., q(j)` converge to an irrational real number. Lean verifies both convergence and irrationality in `UnitaryPrimeChain.irrational_unary_euler_product`. Including the initial prime multiplies the products by a nonzero rational and preserves the obstruction.

Set `D(0)=1` and `D(j+1)=2^u(j)D(j)`. The partial product times `q(j)` is exactly `q(0)D(j)`. The quotients `q(j)/D(j)` strictly decrease, and `(q(j)-1)/D(j)` weakly increase. If the first quotient had rational limit `A/C`, then for every index it would satisfy

```
(q(j)-1)/D(j) ≤ A/C < q(j)/D(j).
```

Consequently the positive integers `r(j)=Cq(j)-AD(j)` would all be at most `C`, with `r(j+1)+C=2^u(j)r(j)`. The interval `C < 2^u(j)r(j) ≤ 2C` determines the exponent uniquely from the state. Some state repeats, and determinism makes all following exponents periodic. Following one period acts on residues modulo the first prime of the periodic tail by an invertible affine map. The phase and residue return to their initial pair after a positive number of steps. A strictly larger prime in the chain would therefore be divisible by that first prime.

A finite limiting support also fails the exact limiting equation. Write it as `P`. Clearing the odd denominators in `(1+257⁻ᵉ)∏_{q∈P}(1+q⁻¹)=2` gives `(257^e+1)∏(q+1)=2·257^e∏q`. The right-hand side has 2-adic valuation one, while the left has valuation at least two as soon as `P` is nonempty. The fixed branch includes 3 in every support.

For a fixed exponent of 257, if the rest of a limiting simple-prime support consists of finitely many primes, all remaining Euler factors are rational. Such a limit cannot have the total abundancy required by the unitary-perfect equation. Applying this observation to all possible limiting supports still requires control of multiple infinite chains, infinitely many components, or infinitely many shifts with several odd child factors.

The Lean module checks the unary-chain assertions. The classification of limiting supports is a separate open step. Replay with `bash replay_unary.sh` using the same pinned toolchain as the exponent certificate. Contributor model `gpt-6.2-astra`.

## Finite remaining supports in the exact branch

After fixing the primes 3, 5, 7, 19, 31, 223, 607 and the exclusive choice of 3967 or 4111, the remaining simple primes cannot be empty or form a single unary chain. This statement allows any factorization of the first remaining prime's shift consistent with unitary balance. It holds uniformly for all the branch's exponents.

Let `B` be the abundancy from the fixed simple primes. The remaining factors from powers of 2 and 257 are at most `H=(1+2⁻²⁴)(1+257⁻³²)`. In both cases `BH<2`. A chain with least prime `p` contributes at most `(p+1)/(p-1)`: the finite identity bounds the product strictly above that prime by `p/(p-1)`. For `p≥11001` the whole abundancy is below two. Checking primes up to 11000 only requires trial division. The odd part of `p+1` can use powers of 257 and ordinary fixed primes that have no previous source. Each ordinary fixed prime can occur only once. The checker also requires its lower and upper abundancy bounds to contain two.

For each surviving least prime let `B'=B(1+1/p)`. The finite identity makes `T=p(1-1/E)` a terminating binary fraction with ones at the successive cumulative exponents of the shifts strictly above `p`; here `E` is the product strictly above `p`. Its value belongs to the closed interval from `p(1-B'H/2)` to `p(1-B'/2)`. The checker computes the initial binary digits common to the entire interval by comparing integer floors of its scaled endpoints. These digits force the following composite chain vertices.

| Fixed choice | Least remaining prime | Forced composite |
| --- | ---: | --- |
| 3967 | 7933 | 15865 = 5 × 3173 |
| 3967 | 8191 | 131047 = 7 × 18721 |
| 4111 | 8191 | 65523 = 3 × 21841 |
| 4111 | 8221 | 16441 = 41 × 401 |

Run `python3 check_single_tail.py` to verify these four exclusions using exact rational arithmetic. The finite search and its application to the unitary-perfect branch have been checked locally in Python.

## Two unary chains are also impossible

In fact the remaining simple support cannot be partitioned into at most two increasing unary chains. The two least vertices may have arbitrary shifts. Write `a=8u` with `u` odd. If 257 divided `u`, then `256^257+1` would divide `2^a+1`. The latter odd integer divides `n`. The former has 257-adic valuation exactly two by the odd-prime lifting-the-exponent formula (or by binomial expansion of `(-1+257)^257+1`). Its quotient by `257²` is 2 modulo 3 and coprime to both 257 and 5. It therefore forces an additional ordinary prime 2 modulo 3. This contradicts the unique supply of 3 from `5+1`. Hence 257 does not divide `u`. The same expansion modulo `257²` now gives `v₂₅₇(2^a+1)=1`.

Of the compulsory simple primes, only the 4111 alternative can supply 257 (exactly once). The power component `257^e+1` supplies none. An interior successor in either unary chain also supplies none, since its odd shift factor is the preceding ordinary prime. Thus the heads must jointly supply at least `e-2≥30` copies. For one chain this already contradicts the small-head bound. For two chains, some head `p` is at least `257^15-1`. Its whole chain contributes at most `1+2/(257^15-2)`. After multiplying the previous bound `H` by this rational factor, the same cutoff and the same four initial digit contradictions hold for the other chain. Because that other head is at most 11000, it is less than every prime of the large chain. Its shift therefore still has only earlier fixed primes and possibly 257 as odd divisors. The updated exact replay includes the enlarged bound.

For three or more chains, all the valuation payments could be concentrated in one very large head, while two smaller heads affect abundancy. The argument above gives no comparable composite obstruction for their joint Euler product.
