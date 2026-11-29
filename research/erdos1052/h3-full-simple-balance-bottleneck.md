# Full simple-prime valuation balance in Erdős 1052 H3

Write $n=2^a\prod_{p\in S}p^{e_p}\prod_{q\in P}q$, where $S$ contains the repeated odd primes, $P$ the simple odd primes, and
$
\sigma^*(n)=(2^a+1)\prod_{p\in S}(p^{e_p}+1)\prod_{q\in P}(q+1).
$

## An exact gap for the external valuation product

Assume the H3 residue and parity conditions $3\nmid n$, $8\mid a$, odd $\omega(n)$, $q\equiv1\pmod3$ for $q\in P$, and even exponents for prime factors congruent to $2\pmod3$. Assume exact $2$-adic and repeated-prime balances
$
v_2(\sigma^*(n))=a+1,\qquad v_p(\sigma^*(n))=e_p\quad(p\in S).
$
If $v_q(\sigma^*(n))\le1$ for each $q\in P$, define
$
D=\prod_{\substack{q\in P\\v_q(\sigma^*(n))=0}}q,\qquad
E=\prod_{r\nmid n}r^{v_r(\sigma^*(n))},
$
where the second product ranges over primes. Unique factorization gives the reduced positive rational identity
$
\frac{\sigma^*(n)}{2n}=\frac E D.
$
Every $D$-prime is $1\pmod3$. The residue hypotheses give $n\equiv1\pmod3$ and every component of $\sigma^*(n)$ is $2\pmod3$, so $\sigma^*(n)\equiv2\pmod3$. Cross-multiplication gives $E\equiv D\equiv1\pmod3$, and $E$ is odd. Consequently $E>1$ implies $E\ge7$. If $7\mid n$, the same argument gives $E\ge13$.

In particular, exact balance at every internal prime together with any external valuation defect implies
$
\frac{\sigma^*(n)}n\ge14.
$
If $2\le\sigma^*(n)/n<14$, the full simple-prime equations $D=1$ and the entire external closure $E=1$ are equivalent. The reverse implication already holds from the lower bound $\sigma^*(n)/n\ge2$, regardless of the upper bound. When both $D$ and $E$ exceed one and the abundance is at least two, coprimality gives $E>D$.

### How many simple primes an external defect would require

Also assume the H3 conditions $a\ge488$ and $e_7\ne1$. Every repeated odd prime is at least 5. Its abundance factor is bounded by $1+p^{-2}$. Therefore the logarithm of the dyadic and repeated core contribution is at most
$
2^{-a}+\sum_{j\ge0}\frac{1}{(5+2j)^2}
\ \le\ 2^{-a}+\frac1{25}+\int_0^\infty\frac{dx}{(5+2x)^2}
=2^{-a}+\frac7{50}
<\frac17.
$
For $0\le x<1$, the Taylor series gives $e^x\le(1-x)^{-1}$, so the core factor is less than $7/6$.

The simple primes are distinct and all are $1\pmod6$. The assumption $e_7\ne1$ excludes 7, so their increasing enumeration satisfies $q_i\ge6(i+1)+1$ for $i\ge1$. With $k=|P|$,
$
\log\prod_{q\in P}(1+1/q)
 \le \sum_{i=1}^{k}\frac1{q_i}
 \le \frac16\sum_{i=1}^{k}\frac1{i+1}
 \le \frac16\log(k+1).
$
The last inequality follows by integrating $1/x$ over $[1,k+1]$. The inequality also covers $k=0$. If the internal valuations are all exact and $E>1$, then $14\le \sigma^*(n)/n < \frac76(k+1)^{1/6}$. Thus $k+1>12^6$, which gives $k\ge2{,}985{,}984$. Each odd component contributes at least one unit to the exact dyadic valuation. Hence $a+1\ge |S|+k$, and $a\ge2{,}985{,}985$ if $|S|\ge2$. Under the additional assumption $|S|\ge28$, the bound is $a\ge2{,}986{,}011$.

### An equation for each simple prime with no simple supplier

Let $C=(2^a+1)\prod_{p\in S}(p^{e_p}+1)$ and put $i_q=\sum_{u\in P}v_q(u+1)$ for $q\in P$. The exact simple equation is $v_q(C)=1-i_q$. Thus $i_q\in\{0,1\}$. When $i_q=0$, the prime $q$ needs one copy from precisely one component of $C$. When $i_q=1$, no component of $C$ may supply it. A simple supplier $u$ is larger than its recipient $q$, because $u+1$ is even and divisible by the odd prime $q$. The simple supplier graph therefore has no directed cycle and each simple prime has at most one incoming edge.

If every prime factor of every $u+1$ with $u\in P$ belongs to the support, let $R=\{q\in P:i_q=0\}$, $T=\sum_{q\in P}v_2(q+1)$, and $b_p=\sum_{q\in P}v_p(q+1)$ for $p\in S$. Multiplying the simple components gives exactly $2^T\prod_{p\in S}p^{b_p}\prod_{q\in P\setminus R}q$. Under exact internal balance the remaining identity becomes
$$
C=2^{a+1-T}\prod_{p\in S}p^{e_p-b_p}\prod_{q\in R}q\ E.
$$
The simple part of $C$ is the square-free product of precisely the primes in $R$. In the local construction below, every new simple prime has $i_q=0$ and $v_q(C)=0$. The required copies are outside the simple supply graph.

## An adaptive countermodel with the full seed and simple capacities

**Claim.** Fix any function $B:\mathbb N\to\mathbb N$. There is a sequence with unbounded $a=v_2(n)$ and unbounded repeated support satisfying every arithmetic antecedent of live H3 apart from unitary perfection. Its complete seed $2^a+1$ divides $n$. Every internal valuation except those at some explicitly identified new simple primes is exact, and each of the exceptions has valuation zero in $\sigma^*(n)$. The abundance is greater than two and tends to a constant less than three. For every prime $r\le B(a)$, including primes outside the support, $v_r(\sigma^*(n))=v_r(2n)$.

### A finite abundance-producing core

The smaller seed-and-repeated-balance model in `h3_upper_route_obstruction.md` already fails at the simple prime 13. Its finite core supplies 266 copies of 13 across 244 components. The construction here uses a finite core with at most one incoming copy at each of its simple primes.

The sieve `analytic_h3_abundant_sieve.py` yields a finite $P_0$ of primes $q\ge13$ with $q\equiv1\pmod6$. Its checked data are
$
m=|P_0|=196651,\qquad
T=\sum_{q\in P_0}v_2(q+1)=384682,\qquad
\max P_0=11275609.
$
For each $q\in P_0$, its total supply from the $P_0$-components is at most one. The sieve independently checks that there is at most one selected supplying prime $p=(6j+2)q-1>q$, and that $q^2\nmid p+1$ for that prime. The parametrization follows because the multiplier is even and $2\pmod3$. Also $T-m$ is odd.

The integer register begins at $S_0=2^{60}$ and multiplies each successive factor $1+1/q$, taking a floor. Its final value is $F=2305843110707114378>2S_0$. If $V=\prod_{q\in P_0}(1+1/q)$, the error from each flooring step is less than one, and its later amplification factor is at most $V$. Summing at most $m$ errors gives $0\le S_0 V-F<mV$. Consequently
$
2<F/S_0\le V < F/(S_0-m)<3.
$
The companion checker verifies these numerical claims. Let $D_0$ be the odd prime factors of the $P_0$-components outside $P_0$. Then $5\in D_0$ because 19 belongs to $P_0$ and $19+1=4\cdot5$. All factors of $q+1$, for $q\in P_0$, are now in $\{2\}\cup P_0\cup D_0$.

### Choosing the seed and repeated exponents

Let $H=\operatorname{lcm}(514,\{q-1:q\in P_0\})$ and put $a=8(1+Hj)$ for sufficiently large integers $j$. Thus $v_2(a)=3$, $a/8\equiv1\pmod{257}$, and $2^a+1\equiv257\pmod q$ for all $q\in P_0$. Since $257\notin P_0$, the seed is disjoint from $P_0$. The binomial expansion of $256^{a/8}+1$ modulo $257^2$ gives $v_{257}(2^a+1)=1$.

Take $S$ to be $D_0$, the full set of seed primes, and any $\lfloor a/8\rfloor$ distinct primes $7\pmod {12}$ above $\max P_0$. Dirichlet's theorem supplies those primes. They are disjoint from the seed because an odd prime $3\pmod4$ cannot divide a square plus one. All seed primes exceed 32: the order of 2 at a seed prime has 2-adic valuation four, so the prime is $1\pmod{16}$. The supplement for $2$ in quadratic reciprocity then shows that 2 is a square modulo the prime, and the order divides half the predecessor. The prime is therefore $1\pmod{32}$. This also verifies every applicable H3 seed congruence, since $v_2(a)=3$. The seed has at most $\lfloor a/5\rfloor$ distinct prime divisors, using $2^a+1<2^{a+1}$ and each divisor greater than $2^5$. In particular
$
|S|\le |D_0|+\lfloor a/5\rfloor+\lfloor a/8\rfloor .
$
The support avoids 3, since the seed and each $P_0$-component are $2\pmod3$.

For each $r\in S\cup P_0$, set
$
b_r=v_r(2^a+1)+\sum_{q\in P_0}v_r(q+1).
$
The choice of $a$ and the simple-capacity check give $b_r\in\{0,1\}$ for $r\in P_0$. Choose $L\ge a$ divisible by 256 and by every $r-1$ for $r\in S\cup P_0$ and every prime $r\le B(a)$. Also require $L>2+\max_{r\in S} b_r$. Assign exponent $L$ to each $r\in S$. Each repeated component contributes zero valuation at every odd prime of $S\cup P_0$ and at each odd prime at most $B(a)$, by Fermat's theorem at a different base and by reduction to 1 at its own base.

### Balancing the original primes with simple helpers

The required new supply at $r\in S$ is $L-b_r$. The required new supply at each $r\in P_0$ is $1-b_r$. For each positive required supply, introduce a simple helper aimed at that target with the prescribed valuation. At 257, if $L-b_{257}$ is even, use two helpers with valuations $1$ and $L-b_{257}-1$. Both are positive and odd. In every case some simple helper gives an odd supply to 257.

To introduce a helper for a target $r$ and positive valuation $c$, impose
$
h\equiv1\pmod{12},\qquad h\equiv r^c-1\pmod{r^{c+1}}.
$
Impose $h\equiv1$ modulo every other prime of $S\cup P_0$, every odd prime at most $B(a)$ other than $r$ or 3, and every earlier helper prime. Use each distinct modulus only once. The skipped modulus 3 is covered by $12$, and $r$ is odd and distinct from 3. The moduli are pairwise coprime, and all specified residues are units. The Chinese remainder theorem and Dirichlet's theorem let us choose $h$ in increasing order above $B(a)$, all earlier helpers, and twice every original component $2^a+1$, $p^L+1$, and $q+1$ with $p\in S$ and $q\in P_0$.

Let $h_0$ be the number of targeted helpers and add $N=a+1-|S|-T-h_0$ padding primes. These are also chosen in increasing order, with the helper avoidance conditions and without a target. This is possible for large $a$, since $h_0\le |S|+m+1$ and
$
N\ge\frac7{20}a-2|D_0|-T-m.
$
Take all helpers and padding primes to have exponent one. Each contributes one unit at 2. The repeated components each contribute one unit at 2 because $L$ is even. Thus the exact dyadic valuation is $|S|+T+h_0+N=a+1$.

### What holds and where balance fails

All primes of $S\cup P_0$ have their precise required valuations, by the choices of $L$ and the helper congruences. The full seed divides $n$. Any prime at most $B(a)$ outside the support occurs in neither the seed nor an original simple component. It is excluded from all repeated components by the exponent choice and from all new components by the avoidance conditions. Thus all valuations through $B(a)$ are exact.

For a new helper or padding prime $h$, the original components are smaller than $h$. An earlier new prime $g$ is odd and $g<h$, so $g+1<h$, and $h$ cannot divide its own component. A later new prime is $1\pmod h$. Consequently $v_h(\sigma^*(n))=0$ and $v_h(n)=1$. The simple-prime equations at precisely these new primes fail. The abundance rises above two because of $P_0$, and tends to $V<3$, since all extra simple primes exceed $5^L$ and
$
\log\left(\frac{\sigma^*(n)/n}{V}\right)
\le 2^{-a}+(|S|+h_0+N)5^{-L}
\le 2^{-a}+(a+1)5^{-a}.
$

An explicit nonempty source of exterior imbalance is the odd part of $5^L+1$. It is greater than one because $L$ is even and positive. None of its odd prime divisors belongs to $S\cup P_0$, by the exponent construction, and all new primes exceed it. At such a prime a genuine UPN with the same support would require valuation zero. Here the valuation is positive and the prime exceeds $B(a)$. Every helper component also has an exterior odd factor. Its part supported on $n$ is exactly $2r^c$ for a targeted helper and 2 for a padding prime. Earlier helpers are avoided by the congruences, and each later prime exceeds the current component. The choice of lower bound on $h$ makes $h+1$ larger than the part supported on $n$, since $c\le L$ at a repeated target and $c=1$ at a simple target.

A genuine UPN must supply all the new simple primes and account for every exterior factor. The gap lemma shows that repairing one of these defects forces the second to be repaired under the other balances and capacities and abundance in $(2,14)$.

All arithmetic H3 clauses hold. The support has at least 5 and 257, so the condition that every repeated prime is at least 128 fails as required. Every $2\pmod3$ prime factor has even exponent and every simple prime is $1\pmod3$. The total prime count is $a+2+m-T$, odd because $T-m$ is odd. Every repeated prime has a distinct odd supplier, and 257 has odd valuation both in the seed and from a simple helper. Only the dyadic membership trigger at $v_2(a)=3$ applies, and its required prime 257 is present. At 257, 65537 and 641, whenever present, the exponent is a multiple of 256, so each displayed nonzero exponent-residue trigger has false premise. Seven is never simple. The helper for 5 contributes at least two copies of 5 to the product excluding components 2 and 5. The failed H3 antecedent is unitary perfection itself.

The adaptive model disproves a deduction of bounded $a$ from these residue clauses, exact dyadic and repeated balance, simple-prime capacities, all prime valuations below any prescribed function of $a$, complete seed membership, and the abundance lower bound. It gives no counterexample with full simple-prime balance. A global argument still needs control of the whole missing simple product $D$ or the whole exterior product $E$.
