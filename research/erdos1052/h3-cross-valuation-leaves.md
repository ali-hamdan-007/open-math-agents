# A common valuation budget for eight leaves in the H3 cardinality search

Let $S$ be the repeated odd prime divisors, choose the distinguished $z\ge257$, and write $F$ for an ordered prefix of $S\setminus\{5,z\}$. The ordinary chain bound on a region is $V$. Use the five existing source rows.

| Repeated target $p$ | Candidate leaf primes |
| ---: | --- |
| 7 | 13, 97, 139, 223, 349 |
| 11 | 43, 109, 241, 439, 967 |
| 17 | 67, 271, 577, 1087, 1699 |
| 19 | 37, 151, 379, 607, 2887 |
| 23 | 229, 367, 919, 1471, 4231 |

Activate a row only if $p\in F$. Remove each $q\in F$ from its row since the ordinary bound already excludes its simple leaf. Each remaining $q+1$ has all prime factors in $\{2,5,p\}$, and the ordinary smooth sum allows at least $1/q$ for that leaf. The rows are disjoint and avoid all four distinct 5-only leaves 19, 79, 199, 499. The following row leaves also contribute to the 5-adic balance when present.

| Leaf $q$ | Row target | $v_5(q+1)$ |
| ---: | ---: | ---: |
| 139 | 7 | 1 |
| 349 | 7 | 2 |
| 109 | 11 | 1 |
| 439 | 11 | 1 |
| 1699 | 17 | 2 |
| 379 | 19 | 1 |
| 229 | 23 | 1 |
| 919 | 23 | 1 |

For a retained subset $H$ of the eligible row $A_p$, define
$$
u=\sum_{q\in H}v_p(q+1),\qquad
w=\sum_{q\in H}v_5(q+1),\qquad
d=\sum_{q\in A_p\setminus H}1/q.
$$
The second sum charges exactly the eight listed leaves when they occur. Each actual omission reduces the chain reciprocal weight by at least its $1/q$. As $e^d\ge1+d$, a row multiplies abundance by at most $f(p,e)/(1+d)$, where $f(p,e)=(1+p^{-e})/(1+p^{-2})$. For an exact $e_p=2$, require $u\le2$ and charge $w+v_5(p^2+1)$ against the shared 5-adic budget. For $e_p=3$, available only when $p\equiv1\bmod3$, require $u\le3$ and charge $w$. For all $e_p\ge4$, drop the own-target capacity constraint, charge $w$ and use the baseline correction $f(p,4)$. The charges used in every case are a lower bound for the actual contribution. For each fixed target $p$ and available 5-budget $b\le4$, maximize this multiplier over the feasible exponent branches and retained subsets of its row to obtain $M_p(b)$. Here the row's own target capacity is checked for its chosen exponent and $M_p$ includes the core factor exactly once.

For $e_5=j\in\{2,4\}$, distribute budget $j$ among the active targets, the other repeated components of the fixed prefix and the 5-only leaves. A non-target fixed repeated component in the square branch charges $v_5(p^2+1)$ and retains its original core factor. In the elevated branch it has no budget charge and uses $f(p,4)$ if $p\equiv2\bmod3$, otherwise $f(p,3)$. Components prime to 5 at exponent two need no correction. For the four 5-only candidates, use their usual minimum omitted reciprocal mass at the available budget and the usual $1/51$ tail saving at $j=2$ with $7\in F$, $13\notin F$. The latter concerns the tail above 13, while the 7-row can deduct at most the separate base weight $1/13$ for the same chain. Exact unitary balance ensures the allocation coming from all actual simple leaves and square components is feasible. Multiplying row factors is valid because the omitted reciprocal masses come from distinct denominators and $\exp(-\sum d_i)\le\prod(1+d_i)^{-1}$. Take the maximum multiplier over all feasible allocations. For $e_5\ge6$, retain the previous unconstrained row bound and multiply by $f(5,6)$. The final abundance bound is the largest of these three cases.

The branch-and-bound search uses the ordered-prefix partition with an unrestricted upper tail and directed rounding at precision $2^{-44}$. For each target and every mask of ineligible leaves, the C++ code precomputes all five values of $M_p$. When a target joins the prefix or an affected leaf becomes repeated, it recomputes the maximum products for the active targets and four 5-only leaves. These values depend only on the masks, the target activations and the forced 13 tail. The remaining repeated components have their own incrementally updated budget table. The two tables represent disjoint sets of components and combine by splitting the remaining 5-adic budget between them. All products and final quotients round upward and each omitted reciprocal rounds downward. The Python checker verifies primality and the eight valuations, enumerates square-branch subsets for other repeated components, and explicitly enumerates every split of the budget among the rows. The five C++ fixed-prefix probes are compared with unrounded rational arithmetic.

## Fixed-region results and reproduction

On the first size-27 barrier of the earlier five-target estimator, the fixed primes outside $\{5,z\}$ are
$$
(7,11,17,23,29,37,41,47,53,59,61,71,83,89,101,103,107,113,131,137,149,151,157,167,173).
$$
The exact branch bounds rounded upward are 1.946892019367 for $e_5=2$, 1.942759434934 for $e_5=4$, and 1.979891203384 for $e_5\ge6$. The size-27 exclusion uses the completed joint-source traversal. The eight-leaf calculation supplies independent fixed-region checks and a stronger prefix estimate. Its redundant size-27 traversal was stopped after the joint-source traversal completed.

Five fixed-region probes, including one with all eight cross-valuation leaves already repeated and therefore excluded, compare directed C++ ceilings against exact rational branch bounds. An independent audit also compared the 800 precomputed low-budget profile entries to exact fractions (five targets, 32 masks and five budgets). The [recorded probe output](sieve/h3-cross-valuation-probes.txt) contains the three branch ceilings of each implementation. To reproduce it, run these commands from the sieve directory.

    g++ -std=c++17 -O3 -Wall -Wextra verify-h3-cross-valuation.cpp -o /tmp/h3-cross-valuation
    python -B verify-h3-cross-valuation.py --probe /tmp/h3-cross-valuation
