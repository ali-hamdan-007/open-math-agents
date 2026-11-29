# Adaptive 5-adic balance rules out nineteen and twenty repeated odd primes

Let $S$ be the full repeated odd prime support in the exact Erdős 1052 H3 branch. Its cardinality includes $5$ and the distinguished $z\ge257$. The previous exclusion through 18 and the following two exclusions give $|S|\ge21$.

## Applying the balance to an entire region

Use the same ordered-prefix regions, fixed repeated primes $F\subset S\setminus\{5,z\}$, parity-sensitive denominator sums, chain upper bound $W$, core bound $K$, and four-term Taylor-tail upper envelope $E(W)$ as in [the chain-tail proof](h3-card-tail-eighteen.md). Write $V$ for the checker's conservatively rounded upper bound on $K E(W)$. The new step applies only after $7$ is **fixed in the prefix**. If $7$ is absent from $F$, use the previous region test unchanged. An out-of-range $W$ still prevents a branch from closing.

For $p\in\{5\}\cup F$ let $f(p,e)=(1+p^{-e})/(1+p^{-2})$. The bound $K$ includes the factor $1+p^{-2}$, so any proven lower bound $e_p\ge e$ on the actual exponent permits multiplication of the region majorant by $f(p,e)$. Set

$$D_F=\sum_{q\in\{19,79,199,499\}\setminus F}\frac1q,\qquad L_F=\prod_{p\in F\setminus\{7\},\ p\bmod 5\in\{2,3\}} f(p,3).$$

Three cases cover all possible exponents, since $e_5$ is even and both $5,7$ are repeated.

1. For $e_5\ge4$, the total abundancy is at most $Vf(5,4)$.
2. For $e_5=2$ and $e_7\ge3$, it is at most $Vf(7,3)$.
3. For $e_5=e_7=2$, $7^2+1=50$ already supplies the entire 5-adic valuation in $\sigma^*(n)=2n$. Every other component is prime to 5. Thus every $p\in F\setminus\{7\}$ with $p\equiv2,3\pmod5$ must have exponent at least three, since $5\mid p^2+1$ and $p$ is repeated. This gives the core correction $L_F$.

In case 3 a simple prime $q$ with $5\mid q+1$ is impossible. In particular each $q$ in the definition of $D_F$ is absent as a simple leaf. Its denominator $q+1$ is respectively $20,80,200,500$. All four are distinct, are composed only of 2 and 5, have positive 2-exponent, lie in the correct residue modulo 3, and are below the fixed cutoff 100000. All four $q$ are primes at least 13. If $q\in F$, the baseline has already removed its allowance and we omit $q$ from $D_F$. Otherwise the fixed-denominator estimate counts an allowance at least $1/q$. Indeed both $C_0/(q+1)$ and the computed refined chain bound are at least $1/q$, so their minimum is too. The first follows from $C_0=(25/12)(14/13)>1+1/13\ge1+1/q$; the second includes $1/q$ plus a nonnegative tail. When a rounded discount is used, the allowance left is at least as large. A later occurrence of $q$ among the unknown repeated primes can only make this phantom candidate impossible in a second way. Thus all four deductions are valid at the current prefix. The proven chain upper bound in this case becomes $W-D_F$.

Combining the two corrections and using $e^{D_F}\ge1+D_F$ gives a case-3 upper bound

$$K L_F e^{W-D_F}\le \frac{V L_F}{1+D_F}.$$

Therefore the maximum of $Vf(5,4)$, $Vf(7,3)$, and $V L_F/(1+D_F)$ can replace $V$ throughout the prefix region. The original partition is still exhaustive. Only the upper bound used for pruning has changed.

## Directed rounding and exhaustive computation

The [checker](sieve/verify-h3-card-tail.cpp) extends the audited integer checker at the point immediately after the ordinary bound. It rounds $f(5,4)$ and $f(7,3)$ upward from their exact rational expressions. It sums $\lfloor2^{44}/q\rfloor$ to form a **lower** bound for $D_F$, then divides $V$ by $1+D_F$ using that lower denominator and rounding the quotient up. For each applicable $p$ it computes the ceiling of

$$f(p,3)=\frac{p^3+1}{p(p^2+1)}$$

and multiplies with upward rounding. All three case estimates therefore remain upper bounds before taking their maximum. The previous test's numerical sentinel $3\cdot2^{44}$ for an out-of-range chain weight is never corrected or used to close a region. The `total<3*scale` guard also skips the refinement for any true computed upper bound of at least three, which is conservative. All primes processed are below the guarded table cutoff of 10000, and the `p^3` expressions use signed 64-bit integers. The fixed-point multiplier uses 128-bit intermediates.

| $|S|$ | Terminal regions | Maximum conservative upper bound |
| ---: | ---: | ---: |
| 19 | 924,644 | 1.999999993293 |
| 20 | 3,401,110 | 1.999999993507 |

The fixed tuple at the first size-21 barrier, omitting $5,z$, is

$$(7,11,17,23,29,37,41,47,53,59,61,71,83,89,101,103,107,113,131).$$

As an independent check, [the exact replay](sieve/verify-h3-card-adaptive-exact.py) reconstructs the worst region at each size and this barrier with unrounded rational products, chain bounds, and discounts. Case ceilings are shown in units of $10^{-12}$ in the order above.

| $|S|$ | $e_5\ge4$ | $e_5=2,e_7\ge3$ | $e_5=e_7=2$ |
| ---: | ---: | ---: | ---: |
| 19 | 1959749546083 | 1999999993173 | 1973184356955 |
| 20 | 1959749546301 | 1999999993395 | 1885976031586 |
| 21 | 1964941431542 | 2005298512518 | 1889477394201 |

At size 21 the second case's rational estimate strictly exceeds two. The tuple is an obstruction to the present estimate. It does not witness a unitary-perfect number. No uniform upper bound on $v_2(n)$ follows.

Run from the `sieve` directory.

```sh
g++ -O2 -std=c++17 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all verify-h3-card-tail.cpp -o /tmp/h3-card-adaptive
for m in 19 20; do /tmp/h3-card-adaptive "$m"; done
/tmp/h3-card-adaptive 21 --adaptive-first
python verify-h3-card-adaptive-exact.py
```

The size-21 run exits with status one after emitting the first barrier.
