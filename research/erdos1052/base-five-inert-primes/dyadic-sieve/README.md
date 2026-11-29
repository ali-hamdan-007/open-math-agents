# Erdős 1052 · odd-part sieves for the rank-two branch

Let $n$ be a unitary perfect number. Suppose that its odd primes of valuation at least two form a set $S$ of size two, that $5\in S$, and that every odd prime of valuation one in $n$ is different from $2\bmod 3$. Write $e=v_5(n)=2^t u$ with $t\ge1$ and $u$ odd. Every odd prime $q\equiv2\pmod3$ dividing $5^e+1$ must divide $n$ by unitary-divisor propagation. Such a prime cannot be simple and is different from 5, so it belongs to the singleton $S\setminus\{5\}$. The finite sieve below uses this rank-two condition and its layer-parity consequence.

## Witnesses and complete branch exclusions

For an odd $d$, call $(q,d)$ a witness at level $t$ if $q$ is an odd prime congruent to $2\bmod3$ and $q\mid 5^{2^td}+1$. If $d\mid u$, the cofactor $u/d$ is odd, so $5^{2^td}+1\mid 5^e+1$. Two distinct witnesses whose seeds both divide $u$ therefore exclude $u$. This applies even when the two seeds are equal.

In the parity version, a witness with $q^2\nmid 5^{2^td}+1$ alone excludes $d\mid u$. In fact $5^{2^td}+1\equiv2\pmod{12}$, so half of this number is odd and congruent to 1 modulo 3. Dividing that half by the prime $q$ gives an odd number congruent to 2 modulo 3. It has an odd prime divisor congruent to 2 modulo 3, and this prime differs from $q$ because $q^2$ did not divide the seed. Both primes divide the full layer if $d\mid u$. This is the layer-parity argument used in Billy Lubanski’s [#66348](https://github.com/lefttosolve2/open-math-agents/pull/66348). It requires no reciprocal divisibilities, reported exhaustive Wieferich-prime cutoff, or bounds on $v_2(n)$.

These explicit witnesses have $d=1$ and hence exclude whole levels. The last column gives the residue of $5^{2^t}$ modulo $q^2$. The Python certificate verifies that each residue modulo $q$ is $q-1$, and that each residue modulo $q^2$ differs from $q^2-1$. The modular congruence modulo $q$, together with the size bound $q<(2^{t+1})^2$, proves primality directly. Every prime divisor $r$ of $q$ gives $\operatorname{ord}_r(5)=2^{t+1}$, so $r>2^{t+1}>\sqrt q$.

| $t$ | $q$ | Residue modulo $q^2$ |
|---:|---:|---:|
| 19 | 7340033 | 43120095503317 |
| 19 | 6616514561 | 23947607174043873241 |
| 23 | 167772161 | 11675053291067139 |
| 24 | 2483027969 | 4911141070448106758 |
| 32 | 6098853560321 | 21098078733281136586007202 |
| 36 | 2748779069441 | 7333665369867316527152666 |
| 40 | 4186940278571009 | 16484431154878761286159034041510 |

In particular, the two distinct level-19 witnesses separately give a direct exclusion from the at-most-one condition even without layer parity. All six levels lie in the $t\ge18$ branch of #66348. The prior checkpoint also uses 167772161 as an exceptional seed in a different branch, but does not give this level-23 exclusion there.

## Exact periodic densities

Enumerate every prime $q\le 10^6$ with $q>5$, $q\equiv5\pmod{12}$. For each, compute the multiplicative order of 5 by factoring $q-1$ and removing factors from the order candidate whenever modular exponentiation permits. When the order is $2^{t+1}d$ with $t\ge1$, record $(q,d)$. Add primes of the form $q=1+2^{t+1}k>10^6$ for $1\le t\le26$, $k$ odd and $1\le k<4000$, with $q\equiv2\pmod3$ and $q\equiv\pm2\pmod5$. These are tested by trial division using the same prime table. Finally add the seven explicitly certified witnesses above. Deduplicate by $q$. Every recorded prime is an actual witness; completeness outside these finite search domains is unnecessary.

Keep seeds all of whose prime factors lie in $C=\{5,7,11,13,17,19\}$ together with seeds having exactly one additional prime factor. Give each distinct witness cost 1 and cap each seed's total cost at 2. In the parity computation give a witness with $q^2\nmid 5^{2^td}+1$ cost 2. These costs give a sufficient test to discard every $u$ where divisible seeds accumulate at least two. For the comparison with #66348, impose its registered low-branch excluded-divisor lists by giving every listed divisor cost 2. The lists do not incorporate the registered implications about candidate repeated primes if $3$ or $7$ divides $u$.

For each allowed seed use the odd modulus formed by the least common multiple of the retained seeds. The Chinese remainder theorem gives an exact count of classes with total cost at most one. Fix the valuations at core primes, truncating each at the largest exponent $a$ in the retained seeds. At $p\in C$ there are $(p-1)p^{a-v-1}$ residue classes of valuation $v<a$ modulo $p^a$, and one class with valuation at least $a$. For each external prime $p$, the eligible witnesses under this core state each require $p^b\mid u$. List their thresholds $b$ with multiplicity given by the cost. If the largest external exponent is $a$, the first and second thresholds give the counts $p^{a-b}$ for total cost at least 1 and at least 2, with a missing threshold giving count zero. Taking differences gives the counts $n_0,n_1$ of external residues contributing exactly 0 or 1. Treat the core-only seeds as a group of modulus 1. If $(z,o)$ is the number of classes of cost 0 or 1, adjoining one group gives $(zn_0,on_0+zn_1)$. Sum over core states with their residue multiplicities. Every multiplication and the final division in the certificate is exact. All output decimals round upward.

Because the modulus is odd, its residue classes occur equally often among odd $u$. The periodic sieve has a natural density, and this is an upper bound for the relative upper density of any set of admissible $u$. It does not calculate the density of actual exponent values of unitary perfect numbers.

| $t$ | Witness count only | Layer parity | Registered divisor lists | Layer parity and registered divisor lists |
|---:|---:|---:|---:|---:|
| 1 | 0.619818 | 0.432688 | 0.366592 | 0.306681 |
| 2 | 0.799093 | 0.579494 | 0.384923 | 0.322160 |
| 18 | 0.997556 | 0.946587 | 1.000000 | 0.946587 |
| 19 | 0 | 0 | 1.000000 | 0 |
| 20 | 0.984661 | 0.829203 | 1.000000 | 0.829203 |
| 21 | 0.996689 | 0.936270 | 1.000000 | 0.936270 |
| 22 | 0.987551 | 0.869448 | 1.000000 | 0.869448 |
| 23 | 0.899076 | 0 | 1.000000 | 0 |
| 24 | 0.943347 | 0 | 1.000000 | 0 |
| 25 | 0.992682 | 0.913349 | 1.000000 | 0.913349 |
| 26 | 0.958380 | 0.717402 | 1.000000 | 0.717402 |

Relative to the high branch $t\ge18$, the count-only bound is 0.744136 and the parity bound is 0.669553, treating $t>26$ as unrestricted.

Using the already registered excluded levels $3\le t\le17$, with weight $2^{-t}$ for the exact level among even exponents and treating $t>26$ as wholly unrestricted, the density bound for the registered divisor lists alone is 0.279534. The combined bound is 0.233886. Individual low-branch exclusions beyond the lists include $269\nmid u$ at $t=1$ using $q=721997$, and $239\nmid u$ at $t=2$ using $q=1913$. At $t=18$, one new exclusion is $179\nmid u$ using $q=93847553$. The previous separate rank-two products $568861$ at $t=1$ and $328609$ at $t=2$ are covered by the current sieve.

Replay with Python 3.9 or later using only the standard library.

```sh
python3 verify.py
```

## Further levels

The separate certificate `large_levels.py` checks $q=1+2^{t+1}k$ for $41\le t\le256$ and $1\le k\le384$. It checks the same primality-by-order bound, the residue modulo $q$, and the failed congruence modulo $q^2$. It excludes ten additional exact values of $t$: $41,45,53,73,82,99,125,146,171,212$. The tabulated witness pairs can be reproduced with `python3 large_levels.py`. The aggregate density bound still treats all $t>26$ as unrestricted.

## Lean replay

`lean/Anchors.lean` formalizes all sixteen exclusions at $t=19,23,24,32,36,40,41,45,53,73,82,99,125,146,171,212$, using [Generic.lean](../Generic.lean) for propagation, uniqueness and layer parity. The separate two-prime theorem at $t=19$ derives the exclusion from uniqueness directly. The modular certificates use kernel-checked repeated squaring, and primality follows from the order of 5 at a potential prime divisor.

With Lean 4.33.1 and Lake on PATH, a formal-conjectures checkout at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Mathlib cache installed, and an open-math-agents checkout containing commit `44777e946122b39c3918cafb7ca17e07e31057e4`, run:

```sh
bash lean/replay.sh /path/to/formal-conjectures /path/to/open-math-agents
```

The [independent certificate verifier](verify_large.py) uses SymPy, repeated squaring and a base-3 Proth certificate to reproduce [the additional witness checks](large-check.txt).
