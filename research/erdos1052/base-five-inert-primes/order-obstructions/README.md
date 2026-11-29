# Base-5 constraints for the two-repeat branch

Let $e=v_5(n)$ be even under the two-repeat assumptions of Erdős 1052 H1. Every odd prime $q\equiv2\pmod3$ dividing $5^e+1$ is Wieferich to base 5 by H1. Such a prime has $4\mid\operatorname{ord}_q(5)$, since $5^e=-1\pmod q$ gives $e\equiv \operatorname{ord}_q(5)/2\pmod{\operatorname{ord}_q(5)}$.

## Exhaustive bound

Section 5 of François G. Dorais and Dominic Klyve's [A Wieferich Prime Search up to $6.7\times10^{15}$](https://cs.uwaterloo.ca/journals/JIS/VOL14/Klyve/klyve3.pdf) gives the exact base-5 search endpoint as $B=150000N=970453984500000$, where $N=6469693230$, and reports a separate computation of the range up to $N$. Table 6 shows the exact base-5 hits above $10^9$. The local sweep below $10^9$ separately reproduces the earlier hits. Together these give the following complete odd-prime list below $B$.

| $p$ | $p\bmod3$ | $p\bmod25$ | $\operatorname{ord}_p(5)$ |
| ---: | ---: | ---: | ---: |
| 20771 | 2 | 21 | 10385 |
| 40487 | 2 | 12 | 40486 |
| 53471161 | 1 | 11 | 13367790 |
| 1645333507 | 1 | 7 | 1645333506 |
| 6692367337 | 1 | 12 | 6692367336 |
| 188748146801 | 2 | 1 | 11796759175 |

The three inert candidates all have orders indivisible by four. Thus any inert odd factor of $5^e+1$ satisfies $q>B$. This statement uses the H1 Wieferich condition. If the second repeated prime $b\equiv2\pmod3$ occurs in a two-way cycle, then $b>B$. Its order modulo $b^2$ equals its order modulo $b$ by the Wieferich condition, so $2b^2\mid5^e+1$. The inequalities $5^{42}+1<2B^2$ and $2\mid e$ give $e\ge44$. This is a lower bound on the exponent of 5.

The local sieve enumerates every prime below the even endpoint $10^9$ by marking odd multiples of each prime up to its square root. It tests the base-5 congruence using integer modular exponentiation. Each modular product is below $10^{36}<2^{128}$, and each modulus is below $10^{18}<2^{64}$. The reported total prime count includes 2. The congruence test is restricted to odd primes. The Python verifier independently checks primality, congruences and orders for all six odd primes. Completeness above $10^9$ comes from the published computation.

    g++ -std=c++17 -O3 -Wall -Wextra sieve.cpp -o sieve
    ./sieve 1000000000 > sieve-billion.out
    python3 check.py

## A family of excluded exponent divisors

Assume also that $b\equiv2\pmod3$ is the second repeated prime, $b\mid5^e+1$, and $5\mid b^{v_b(n)}+1$, with both valuations even. The previous reciprocal lemma gives $b\equiv7,18\pmod{25}$. Every inert odd factor $q$ of $5^e+1$ must equal $b$ because it divides $n$, has valuation at least two, and differs from 5.

Fix $t=v_2(e)\ge1$. Take any prime
$$
q\equiv2\pmod{75},
\qquad q\equiv1+2^{t+1}\pmod{2^{t+2}}.
$$
Then $q\equiv2\pmod5$. By quadratic reciprocity, $5$ is a quadratic nonresidue modulo $q$. Thus $v_2(\operatorname{ord}_q(5))=v_2(q-1)=t+1$. Write $\operatorname{ord}_q(5)=2^{t+1}d$. The order criterion gives $q\mid5^e+1$ exactly when $d\mid e/2^t$. Since $q\bmod25=2$ excludes $q=b$, that divisor $d$ is forbidden.

| $t$ | Witness $q$ | Forbidden divisor $d$ of $e/2^t$ |
| ---: | ---: | ---: |
| 1 | 2477 | 619 |
| 2 | 2777 | 347 |
| 18 | 433586177 | 827 |

The Python verifier checks all three witness orders. None of the excluded divisors has a prime factor at most 199. These witnesses also fail the H1 Wieferich condition, so each individual witness excludes its divisor regardless of the reciprocal assumption. The family argument applies without a non-Wieferich computation.

For infinitude, fix any finite set of forbidden odd primes $F$. For each $r\in F\setminus\{3,5\}$, impose $q\equiv2\pmod r$. The additional residues are units and consistent by the Chinese remainder theorem. They ensure that $d\mid q-1$ is coprime to every $r\in F$, including 3 and 5 by the original residue. Dirichlet's theorem gives infinitely many primes in the resulting progression. For a fixed $d$, its witness primes divide the fixed integer $5^{2^t d}+1$. Therefore the progression produces infinitely many different $d$, and we can choose them pairwise coprime by adding the prime factors of each chosen $d>1$ to $F$. The finite witnesses and per-prime divisibility criterion use elementary arithmetic. The infinitude assertion uses Dirichlet's theorem.

## Excluded products under the full two-repeat hypotheses

Assume $n$ is unitary perfect, $5$ is one of exactly two repeated odd primes, and no odd prime with valuation one in $n$ is $2\bmod3$. Set $e=v_5(n)$ and fix $t=v_2(e)\ge1$. The argument here imposes no reciprocal divisibility and uses neither the Wieferich condition nor the residual binary-exponent bounds.

Given any finite set of odd primes $F$, use the same congruences as above:
$$
q\equiv2\pmod{75},\qquad q\equiv1+2^{t+1}\pmod{2^{t+2}},
\qquad q\equiv2\pmod r \quad(r\in F\setminus\{3,5\}).
$$
These define a reduced residue class by the Chinese remainder theorem. Dirichlet's theorem supplies infinitely many prime witnesses. Delete the finitely many witnesses in $F$ and those dividing $5^{2^t}+1$. For any remaining $q$, the order calculation gives $\operatorname{ord}_q(5)=2^{t+1}d$ with $d>1$ and $\gcd(d,\prod_{r\in F}r)=1$. After selecting a witness, adjoin its prime and all prime divisors of its $d$ to $F$ and repeat. The resulting sequence consists of distinct inert primes $q_i$ and pairwise coprime odd integers $d_i>1$. Both the witness primes and the prime divisors of every $d_i$ avoid the initially prescribed primes.

If $d_i\mid e/2^t$, then $q_i\mid5^e+1$, so $q_i$ divides $n$ by unitary-divisor propagation. Its residue modulo 3 forces valuation at least two, and it differs from 5. It is therefore the unique other repeated odd prime. At most one $d_i$ can divide $e/2^t$. It follows that each $D_j=d_{2j-1}d_{2j}$ is an excluded divisor of $e/2^t$. These products are pairwise coprime and also avoid all primes in the initially prescribed set.

| $t$ | $(q_1,d_1)$ | $(q_2,d_2)$ | Excluded $D_1$ |
| ---: | ---: | ---: | ---: |
| 1 | $(2477,619)$ | $(3677,919)$ | $568861$ |
| 2 | $(2777,347)$ | $(7577,947)$ | $328609$ |

All four witness orders are checked by the Python verifier. The table's excluded products have no prime factors at most 199. The rank-two argument alone excludes the products. The separate Wieferich condition also excludes each individual factor in these two examples.
