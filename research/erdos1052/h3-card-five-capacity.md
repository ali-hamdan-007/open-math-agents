# Exact 5-adic capacity and the forced simple prime 13

For an instance of the exact H3 branch, the adaptive ordered-prefix search from [the adaptive balance proof](h3-card-adaptive-balance.md) can be sharpened anytime $7$ occurs in the fixed repeated set $F$. Use the same previously proved ordinary region majorant $V$, the same factor corrections $f(p,e)=(1+p^{-e})/(1+p^{-2})$, and the same $L_F=\prod_{p\in F\setminus\{7\},\,p\bmod5\in\{2,3\}} f(p,3)$. The original baseline discounts leaves with $p\in F$ in full, so all new deductions skip those leaves.

Suppose $e_5=2$. The component $5^2+1=26$ forces $13\mid n$. If $13$ is simple, its valuation one in $\sigma^*(n)=2n$ is fully supplied by that component, so no other component divisible by 13 is possible. In particular 13 has no simple parent in the chain construction. Since $13+1=2\cdot7$ with $7$ repeated, 13 is a leaf in that case, and its entire chain has weight exactly $1/13$. If 13 is repeated it has no such simple chain. The denominator 14 is composed of 2 and the fixed prime 7, and is below the baseline cutoff. When $13\notin F$ its baseline per-leaf calculation uses $1/13+2/102$, since $2\cdot13-1=25$ is composite and $8\cdot13-1=103$ is prime. Both that value and $C_0/14$ are at least $1/13+1/51$ (the former equals it). Thus replacing the allowance by $1/13$ saves at least $1/51$ from $W$. With $13\in F$ the baseline has already excluded the denominator. Define $T_F=1/51$ if $13\notin F$ and $T_F=0$ otherwise.

Put $A_F=\{19,79,199,499\}\setminus F$ and $c_q=v_5(q+1)$. The four values are $1,1,2,3$, respectively. All denominators are distinct from 14. The actual simple leaves among these candidates form a subset $B$ with $\sum_{q\in B}c_q\le2$ since $e_5=2$ and the full 5-adic valuation of $\sigma^*(n)$ equals two. The omitted candidates each save at least $1/q$ in the baseline fixed-denominator calculation, as shown in the previous adaptive proof. Hence a simultaneous valid deduction is

$$P_F=\min_{B\subseteq A_F,\,\sum_{q\in B}c_q\le2}\;\sum_{q\in A_F\setminus B}1/q.$$

If $e_7=2$ too, the entire budget has already been used by $7^2+1=50$ and the deduction is instead $D_F=\sum_{q\in A_F}1/q$. There is no double counting with $T_F$, since the five candidate denominators are distinct. In each case, an allowed leaf chain that happens to intersect a different chain only makes the sum of their individual upper allowances looser. The underlying actual chain partition ensures there is no overlooked positive contribution when an impossible leaf is removed.

As $e^u\ge1+u$ for $u\ge0$, the three branches $e_5\ge4$, $e_5=2,e_7\ge3$, and $e_5=e_7=2$ now have respective upper bounds

$$Vf(5,4),\qquad Vf(7,3)/(1+T_F+P_F),\qquad VL_F/(1+T_F+D_F).$$

Use their maximum, or retain $V$ when $7\notin F$. The region partition and all other deductions are identical to those of [the adaptive balance proof](h3-card-adaptive-balance.md). Each $1/q$ and $1/51$ is rounded **down** at scale $2^{44}$ before being added to the denominator of a new quotient. All sixteen subsets are tested when minimizing the omitted weight. A minimum of lower bounds is again a lower bound on the exact minimum. The division then rounds its upper numerator divided by the lower denominator **up**. The products of corrections also round up. The baseline sentinel for an unusable estimate remains excluded from all corrections. The separate [exact replay](sieve/verify-h3-card-capacity-exact.py) enumerates subsets by cardinality, computing the total eligible reciprocal mass minus the maximum mass of a feasible subset with unrounded fractions. It also independently reconstructs the unrounded fixed-chain baselines.

## Exact search

| $|S|$ | Closed regions | Conservative upper bound | Unrounded tightest region, rounded up |
| ---: | ---: | ---: | ---: |
| 21 | 2,012,842 | 1.999999970452 | 1.999999970361 |
| 22 | 6,408,456 | 1.999999998304 | 1.999999998160 |
| 23 | 23,391,405 | 1.999999999681 | 1.999999999610 |

The count $|S|$ includes $5$ and $z\ge257$. Joining these exclusions with the independently established smaller ones proves $|S|\ge24$.

At size 24 the first fixed estimator obstruction has the additional primes

$$(7,11,17,23,29,37,41,47,53,59,61,71,83,89,101,103,107,113,131,137,149,151).$$

The unrounded case estimates, rounded upward to twelve decimal places, are $2.002149859827$, $1.990256726386$, and $1.890584792639$. The first exceeds two. This leaves the case $e_5\ge4$ open for this estimate.

Run from the `sieve` directory.

```sh
g++ -O3 -std=c++17 verify-h3-card-tail.cpp -o /tmp/h3-card-tail
for m in 21 22 23; do /tmp/h3-card-tail "$m"; done
python verify-h3-card-capacity-exact.py
```
