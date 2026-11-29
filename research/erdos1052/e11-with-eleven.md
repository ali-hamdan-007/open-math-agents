# The exponent-eleven branch with 11 dividing the number

Suppose $n$ is unitary perfect, its unique repeated odd prime is 3,
$v_3(n)=11$, and $5,7,11,17,67,83,331,661$ divide $n$. These assumptions
hold in the $11\mid n$ case of H1 of the reduction
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R3`. Write $a=v_2(n)$.
Then

1. $a\not\equiv2\pmod4$.
2. At least two of 19, 23, 31 divide $n$.
3. If $a$ is an odd multiple of three, then $19\mid n$.
4. If $a$ is an odd multiple of nine, then
   $19,23,31,43,47,61,127$ all divide $n$. Under the leased target's
   exclusion of odd multiples of 27, exactly one further simple prime
   supplies a single remaining unit of 3-adic valuation.

Let $P$ be the odd prime divisors other than 3. Each occurs exactly once.
The unitary identity is

$$
(2^a+1)(3^{11}+1)\prod_{p\in P}(p+1)
=2^{a+1}3^{11}\prod_{p\in P}p .
$$

Use the fixed set $K=\{5,7,11,17,67,83,331,661\}$ and its subset
$D=K\setminus\{5,11\}$. The factors $3^{11}+1=4\cdot67\cdot661$,
$67+1=4\cdot17$, $661+1=2\cdot331$, $331+1=4\cdot83$, and
$83+1=12\cdot7$ supply one unit at each prime of $D$.
Thus no $p\in P\setminus D$ has $p+1$ divisible by an element of $D$.
The known components at $3$ and $K$ supply 16 units at 2, giving
$a\ge15$. Also $\sum_{p\in K}v_3(p+1)=5$. The total cost
$\sum_{p\in P\setminus K}v_3(p+1)$ is at most six. If $a$ is an odd
multiple of three, $9\mid2^a+1$, and the budget falls to four.

## Simple-prime chains

Put $R=P\setminus D$. For each prime $r\in R$ whose successor $r+1$
has a prime divisor from $R$, select one such divisor, its child.
It is smaller than $r$. No two primes can select the same child $p$,
since then $p^2\mid\sigma^*(n)$ despite $v_p(2n)=1$. The resulting
chains partition $R$. Starting with the member of a chain with no child
and following its possible parents, every next prime $s$ satisfies
$s=2kp-1$ for a positive integer $k$.

A chain starting at $p$ has total abundance at most $B(p)=(p+1)/(p-1)$.
Indeed, $B$ decreases, and $(1+1/p)B(2p-1)=B(p)$, giving the bound by
backward induction. The denominator of the first prime $q$ of a chain
satisfies $q+1=2^k3^j$ with $k\ge1$. Every odd divisor of $q+1$ divides
$n$ by the displayed identity, and no element of $D$ can divide $q+1$.
If $q+1$ had a prime factor from $R$, the construction would give it a
child. Both 5 and 11 are such initial primes. Their costs
$v_3(6)=v_3(12)=1$ were included in the fixed total of five.
If $a\equiv2\bmod4$, the seed is divisible by 5, so no $r+1$ from
$P$ can be divisible by 5. In that case the chain at 5 consists solely
of 5.

## Finite comparison

The checker bounds the maximum abundance of a chain starting at $q$
when its later terms have total 3-adic cost at most $b$. Beyond 10000 use
$B(q)$. Otherwise test every possible prime parent $r=2kq-1\le10000$.
Discard known absent primes and primes in $D$, and discard a parent whose
successor is divisible by a known absent prime or a prime in $D$.
Deduct $v_3(r+1)$ before bounding the rest of its chain. The first prime
of this progression above 10000 gives an upper bound $B(r)$ for every
untested possibility, including a chain that stops.

For a budget $b$ of six or four, enumerate all possible roots with
$q+1=2^k3^j<2^{18}$ and $0\le j\le b$. The 5 and 11 chains are
mandatory. Every other root is optional and consumes $j$ units on
selection. A finite maximization allocates the rest of the cost among
the selected chains. Maximizing separate chain bounds can include
incompatible choices, which still gives an upper bound.

For each $j$, let $d$ be the first $2^k3^j\ge2^{18}$. Ignoring both
primality and 3-adic cost, the product for the remaining roots is at most
$d/(d-4)$. In fact,

$$
\prod_{i\ge0} B(2^i d-1)
=\prod_{i\ge0}(1-2/(2^i d))^{-1}
\le(1-4/d)^{-1},
$$

using $\prod_i(1-x_i)\ge1-\sum_i x_i$ for each finite partial product.
Multiplying the result by
$(1+2^{-15})(1+3^{-11})\prod_{p\in D}(1+1/p)$ accounts for all
remaining factors. The following ceilings follow by exact rational
arithmetic.

| Assumption tested | Remaining 3-adic budget | Upper bound for $\sigma^*(n)/n$ |
| --- | ---: | ---: |
| $a\equiv2\bmod4$ | 6 | 1.970086229244 |
| $19,23\nmid n$ (both absent) | 6 | 1.945162198432 |
| $19,31\nmid n$ (both absent) | 6 | 1.931963855355 |
| $23,31\nmid n$ (both absent) | 6 | 1.980893877281 |
| $a$ odd, $3\mid a$, and $19\nmid n$ | 4 | 1.990895422785 |

Each line contradicts abundance two. Run
`python verify_e11_with_eleven.py` from this directory to reproduce the
comparisons. These finite exclusions leave the uniform upper bound on
$a$ open.

## Odd multiples of nine

Here $2^9+1=3^3\cdot19$ divides the seed, which leaves at most three
3-adic units beyond the original fixed components. The seed supplies 19
and $19+1=20$ supplies 5. Thus the chain rooted at 5 is exactly $(5,19)$.
Delete 5 and 19 as divisors of any remaining successor, and account for
the chain with the fixed factor $(6/5)(20/19)$. The same test with each
candidate prime excluded gives the following upper bounds.

| Absent candidate | Upper abundance |
| ---: | ---: |
| 23 | 1.945626410496 |
| 31 | 1.916231336760 |
| 43 | 1.975725863140 |
| 47 | 1.993176288770 |
| 61 | 1.980326733261 |
| 127 | 1.998361212780 |

Consequently $K'=\{5,7,11,17,19,23,31,43,47,61,67,83,127,331,661\}$
is contained in $P$. Its odd abundance together with the repeated
component at 3 is exactly $1099511627776/554199749739$.
Its successors consume seven units at 3. The H1 antecedent
$a\bmod54\ne27$ implies $v_3(a)=2$ in this case. Writing $a=9u$,
one has $u$ odd and $3\nmid u$. Since $2^9=-1+27\cdot19$,
the binomial expansion modulo 81 gives $v_3(2^a+1)=3$. It follows that

$$
\sum_{q\in P\setminus K'}v_3(q+1)=11-7-3=1.
$$

In particular exactly one such $q$ is two modulo three, and $9\nmid q+1$.
