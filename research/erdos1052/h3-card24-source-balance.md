# Source balances exclude twenty-four and twenty-five repeated odd primes

Let $S$ be the full set of repeated odd prime divisors in the exact Erdős 1052 H3 branch. The mixed 5-adic search stopped at the size-24 support $S=\{5,z\}\cup U$, where $z\ge257$ and

$$U=\{7,11,17,23,29,37,41,47,53,59,61,71,83,89,101,103,107,113,131,137,149,157\}.$$

Let $V$ be the ordinary region bound and set $f(p,j)=(1+p^{-j})/(1+p^{-2})$. In the mixed 5-adic calculation the respective bounds for $e_5=2,4,\ge6$, rounded up, are 1.980086465685, 1.978015092487, and 2.003523307530. Write $H$ for the last, unrounded bound.

## Two elementary closures of this region

**The 7-adic leaf bound.** If $e_7\ge3$, multiply $H$ by $f(7,3)=344/350$. If $e_7=2$, the primes 13 and 97 cannot both be simple leaves, since their successors $14=2\cdot7$ and $98=2\cdot7^2$ would provide three units to $v_7(\sigma^*(n))=2$. Both denominators occur in the smooth list. The baseline allowance for each is at least the reciprocal of its candidate prime. The simple-chain weight thus decreases by at least $1/97$, giving an upper bound $H/(1+1/97)$. These two ceilings are 1.969177193687 and 1.983079192147.

**Repeated successors.** The high branch also closes using repeated-prime valuations and forced factors. The six primes $p=(53,89,103,113,137,149)$ have $p^2+1$ divisible by the respective primes $q=(281,233,1061,1277,1877,653)$. Each $q$ is $2\pmod3$, outside the fixed support and different from $z$, since $z\equiv65\pmod{96}$. Such a prime cannot divide $n$, so $e_p>2$ for all six. Moreover both $47^2+1$ and $83^2+1$ are divisible by 13. If either exponent is two, 13 occurs once in $n$ and this source already provides its full valuation. Then the simple leaf 13 (with denominator 14) has no simple parent. Removing its baseline tail $1/51$ gives upper bound 1.964994013155. Otherwise $e_{47},e_{83}>2$. For all eight forced exponents above two the sharpened lower exponent is four at $p\equiv2\pmod3$, and three at $p=103$. Finally $17^2+1=2\cdot5\cdot29$ and $41^2+1=2\cdot29^2$ prevent $e_{17},e_{29},e_{41}$ from simultaneously equaling two. All three exponents are even. If the elevated exponent is at 17, 29, or 41, the corresponding abundance ceilings, including the eight preceding factors, are respectively 1.993945855029, 1.998447918874, or 1.999632524423.

## Simultaneous 5-adic costs for repeated components and simple leaves

Use the ordinary region majorant from [the chain-tail proof](h3-card-tail-eighteen.md) and the forced 13 tail from [the size 21–23 proof](h3-card-five-capacity.md). Let $F$ be a fixed initial segment of the ordered set $S\setminus\{5,z\}$. Let $P$ consist of its primes congruent to 2 or 3 modulo 5. When $p\in P$ has exponent two, its cost to the 5-adic valuation is $v_5(p^2+1)$. If its exponent differs from two, its minimum possible exponent $d_p$ is four when $p\equiv2\pmod3$ and three otherwise. This gives a repeated-prime correction $f(p,d_p)$. In addition, each simple leaf $q$ from $A=\{19,79,199,499\}\setminus F$ costs $v_5(q+1)$.

For $e_5=j\in\{2,4\}$, exact balance gives a joint budget of $j$ for both groups. Enumerate all subsets of paid repeated components and retained leaves whose total cost is at most $j$. For a feasible pair, multiply $f(5,j)$ by the factors $f(p,d_p)$ for every unpaid $p$, then divide by $1+T+\sum 1/q$, with the sum over all omitted leaves and $T$ the forced 13 tail described below. The maximum of these factors over feasible pairs bounds the region. The checker computes the maximum repeated-component factor for each budget by descending one prefix at a time, using its previous array of budget maxima. It tries all splits of $j$ between leaves and components, and finds the least omitted leaf mass at each available leaf budget. The Python replay separately enumerates the paid subsets.

## Applying several leaf bounds to ordered prefixes

For each target $p$ in the table, use its row when $p\in F$. Delete every candidate $q\in F$ from the row because the baseline already removed that leaf.

| Target $p$ | Candidate simple leaves $q$ |
|---:|---|
|7|13, 97, 139, 223, 349|
|11|43, 109, 241, 439, 967|
|17|67, 271, 577, 1087, 1699|
|19|37, 151, 379, 607, 2887|
|23|229, 367, 919, 1471, 4231|

Every $q+1$ is even, is $2\pmod3$, has all prime factors in $\{2,5,p\}$, and is at most 100000. Thus the baseline included at least $1/q$ for every candidate left in a row. Charge $v_p(q+1)$ when $q$ is a simple leaf. When $e_p=j$ the total charge of simple leaves in the row is at most $j$ by exact balance. Let $D_{p,j}$ be the minimum total omitted reciprocal mass over all subsets of charge at most $j$. For $e_p=2$ or 3 the multiplier due to this row and core factor $p$ is at most $f(p,e_p)/(1+D_{p,e_p})$. For $e_p\ge4$ use $f(p,4)$ and disregard the row. Take the largest of the admissible cases, omitting three when $p\equiv2\pmod3$, and call it $M_p$.

The five rows are disjoint, so their multipliers can be multiplied. Indeed the exponential chain majorant loses a factor $e^{-D}\le1/(1+D)$ on each applicable row. The 5-adic capacity row of four original leaves is disjoint from all five new rows. At $e_5=2$, the extra $1/51$ from the 13 chain is also available. If 13 is present as a simple leaf, this removes its tail. If it has also been counted among the missing leaves at seven, that deduction removes only $1/13$, and the same baseline allowance was at least $1/13+1/51$. At $e_5\in\{2,4\}$, use the smaller of (i) the original mixed correction and (ii) $f(5,e_5)\prod M_p/(1+D_{5,e_5}+T)$, where $T=1/51$ only at $e_5=2$ with $7\in F,13\notin F$, and $T=0$ otherwise. In (ii) the mixed repeated-source penalties are omitted because these may concern a repeated prime already included in the five new factors. At $e_5\ge6$, use $f(5,6)\prod M_p$.

The C++ checker precomputes each row correction for all 32 exclusion masks. When $p$ joins a prefix its row is activated. Each of its five candidates exceeds $p$, so its mask can be updated monotonically as the prefix grows. All reciprocal masses are rounded down at scale $2^{44}$, and the quotients and products of multipliers are rounded up. The independent Python replay tests the source factorizations, candidate primalities, denominator support, distinctness, exact branch bounds on the previously open tuple, and the tightest size-24 region in the [saved checker output](sieve/h3-card24-source-balance.txt).

The size-24 run closes 15,124,057 terminal regions. Its largest conservative upper bound is 1.999999999437. Exact reconstruction at that region gives ceilings 1.999999999352, 1.973505839269, and 1.974428233106 for the three branches. Combined with the previous sizes this proves $|S|\ge25$.

The unchanged seven-source checker also closes size 25. It visits 49,820,177 terminal regions, with largest conservative upper bound 1.999999999293. An independent UBSan build completed the same traversal with no sanitizer findings, and exact reconstruction of its tight region gives the three ceilings 1.999999999158, 1.973505839077, and 1.974428232915. Thus size 25 is impossible and the live H3 branch satisfies $|S|\ge26$. The [saved size-25 output](sieve/h3-card25-source-balance.txt) records the reproducible search result.

Run from the [sieve directory](sieve/). The C++ search takes the support cardinality as its argument.

```sh
g++ -O3 -std=c++17 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all verify-h3-card-source-balance.cpp -o /tmp/h3-seven-sup
/tmp/h3-seven-sup 24 > h3-card24-source-balance.txt
/tmp/h3-seven-sup 25 > h3-card25-source-balance.txt
python verify-h3-card-source-balance.py
```
