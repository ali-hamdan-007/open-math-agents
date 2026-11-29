# Every prime factor of the odd cofactor exceeds 997

Consider the $11\mid n$ case of H1 of
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R3`.
Suppose $a=v_2(n)\equiv9\bmod18$ and write $a=9u$. Then every prime
divisor of $u$ is at least 1009, and **$a\ge9081$**.

The argument uses unitary perfection, the unique repeated odd prime
$3$ of exponent $11$, the H1 forbidden-divisor list, and the
[verified odd-nine core](e11_with_eleven.md). Write $P$ for the simple
odd prime divisors of $n$. The core contained in $P$ is

$$
K=\{5,7,11,17,19,23,31,43,47,61,67,83,127,331,661\}.
$$

Its successors supply seven units at 3. The seed $2^a+1$ supplies
three, leaving exactly one prime $y\in P\setminus K$ congruent to two
modulo three, with $v_3(y+1)=1$. No member of $K$ that is two modulo
three divides the seed. Indeed, $5,11,17,83$ already receive their full
valuation from $19+1,43+1,67+1,331+1$, respectively. The orders of 2
modulo 23 and 47 are odd. The same core proof shows
$\sum_{p\mid u,\;p\equiv2\bmod3}v_p(u)\le1$.

## The forbidden divisors and the two residue classes of $u$

Here $u$ is odd. For even $d$, the residue $a\bmod(2d)$ is odd and
cannot equal $d$. For odd $d$, this exclusion is exactly $d\nmid a$,
which is equivalent to $d/\gcd(d,9)\nmid u$. Taking the
divisibility-minimal elements of this transformed H1 list gives exactly
the following 19 primes:

$$
3,5,7,11,13,17,19,23,29,37,41,47,59,67,83,97,131,149,157.
$$

In particular $3\nmid u$. If $u\equiv1\bmod3$, all its prime factors are
one modulo three. If $u\equiv2\bmod3$, precisely one factor $p$, counted
with multiplicity, is two modulo three. In that case $y$ divides
$(2^p+1)/3$ and is supplied by the seed, since this quotient is $p$ modulo
three. Thus no other unitary component can supply $y$.

More generally, any prime $y\equiv2\bmod3$ has $3\nmid y-1$.
Exponentiation by nine is injective modulo $y$ on the nonzero residues,
so $y\mid2^{9u}+1$ if and only if $y\mid2^u+1$. The quotient
$(2^u+1)/3$ is $u\bmod3$, by expanding $(-1+3)^u$ modulo nine.
When $u\equiv1\bmod3$ the seed has **no** prime factor two modulo three.
Otherwise its only possible such factor would appear to exponent one
and give the quotient residue two.

## Exhausting prime divisors $p\le997$

For each remaining prime $p\mid u$, $9p\mid a$ with odd quotient. Hence
$2^{9p}+1$ divides the seed. The checker starts with 19 and certified
prime divisors $q$ of $2^{9p}+1$. It tests primes $q\le10^6$ with
$q\equiv1\bmod2p$ and a short list of additional candidates by modular
exponentiation. These tests need only find enough divisors for a
contradiction. Every additional candidate is also checked for primality
by exact trial division.

Three tests use the one-supplier condition.

- If $q^2\mid2^{9p}+1$ for $q\ne3$, simplicity is violated.
- If $p\equiv1\bmod3$ and a seed divisor $q\equiv2\bmod3$ is found,
  the injectivity argument above gives $q\mid(2^p+1)/3$. This quotient
  is one modulo three. Its prime factors two modulo three must have even
  total multiplicity, contradicting the single possible simple factor $y$.
- If $p\equiv2\bmod3$ and a forced nonseed component supplies a prime
  two modulo three outside $K$, it supplies $y$ a second time.

The checker also propagates all known simple components. It initializes
the valuation counts with the lower bounds from the seed (three at 3,
one per known other seed prime) and from $3^{11}+1=4\cdot67\cdot661$.
For each known simple prime $q$, it factors $q+1$ and adds its valuations.
Every new odd prime other than 3 is itself simple and is processed once.
A count exceeding 11 at 3, or one at any other odd prime, contradicts
$\sigma^*(n)=2n$.

Two large seed primes have short certificates. For $p=61,199$, put
$Q=(2^p+1)/3$. In each case the checker verifies a factored divisor
$F\mid Q-1$ with $F^2>Q$, $3^{Q-1}\equiv1\bmod Q$, and
$\gcd(3^{(Q-1)/r}-1,Q)=1$ for every prime $r\mid F$. The order of 3
modulo any prime factor of $Q$ therefore contains the full $r$-part of
$Q-1$ for every $r\mid F$. Each such prime factor exceeds $\sqrt Q$,
proving $Q$ prime.

| $p$ | Verified prime divisor $t$ of $Q+1$ | Contradiction |
| ---: | ---: | --- |
| 61 | 1824726041 | $3^4\mid t+1$, exceeding the one remaining unit |
| 199 | 197002597249 | $5^3\mid t+1$, while 5 is simple |

The discovery factors $1533926272849$ for $p=547$ and $4668478921$ for
$p=691$ come from the Cunningham Project's odd-exponent $2^n+1$ table,
rows 547 and 691. The checker proves their primality and divisibility
independently. [Cunningham Project main tables](https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt)

There are 168 primes through 997. The prime 2 is absent because $u$ is
odd, and the forbidden-divisor list rules out 19 more. The exact test
excludes **all 148 remaining primes**, leaving zero survivors. Running
`python verify_e11_odd_nine_residual.py` reproduces the count and the
per-prime comparisons using only the Python standard library.

Finally, $u=1$ would give $a=9$. The compulsory components at $3$ and
$K$ contribute 40 units of dyadic valuation, so $a+1\ge40$ excludes
that case. Thus $u>1$ has a prime divisor. Since the next prime after
997 is 1009, $u\ge1009$ and $a=9u\ge9081$.

## Obstruction to any fixed finite list of valuation tests

For every fixed finite set $W$ of primes, the odd-nine structural
hypotheses, the one-supplier condition, the abundance inequality
$\sigma^*(n)/n>2$, and the exact equations $v_r(\sigma^*(n))=v_r(2n)$
for every $r\in W\cup K\cup\{2,3\}$ admit arbitrarily large exponents.
The following construction shows why the sieve cannot yield an upper
bound merely by choosing a fixed finite list of target primes.

Take $B=K\cup\{137,487\}$. Since $138=2\cdot3\cdot23$ and
$488=8\cdot61$, its simple components introduce no new odd prime
outside $\{3\}\cup B$. With the component at $3^{11}$, their dyadic
cost is 44 and their odd abundance is
$17592186044416/8784902138949>2$. The prime 137 supplies the sole
remaining unit at 3. If the seed has the same valuations as 513 at
all primes in $B\cup\{3\}$, every member of $B$ has received exactly one
unit apart from $J=\{43,47,127,137,487\}$, which have received zero.

Let $V$ consist of the odd primes in $W\cup B\cup\{3\}$. Choose a
prime $p>\max(1009,\max V)$ congruent to one modulo 3 and modulo
$\varphi(r^{v_r(513)+1})$ for every $r\in V$.
Dirichlet's theorem provides arbitrarily large such $p$. Put $a=9p$.
For each $r\in V$, Euler's theorem gives $2^a+1\equiv513\bmod
r^{v_r(513)+1}$, so the exact valuations agree. All H1 divisor
exclusions hold for $a$ and $u=p$ has no prime factor two modulo three.

For each $r\in J$ choose a distinct simple prime $h_r>2^a+1$ with
$h_r\equiv r-1\bmod r^2$ and $h_r\equiv1\bmod s$ for every
$s\in V\setminus\{r\}$. Also require $h_r\equiv1\bmod12$.
The congruences are compatible and define a reduced residue class.
Dirichlet's theorem again gives the choices. Add $a-48$ more distinct
simple primes, each larger than $2^a+1$ and congruent to one modulo
$12\prod_{s\in V}s$. Define $n$ using $2^a$, $3^{11}$, all primes in
$B$, and all of these additional simple primes.

At 2 the total cost is $44+5+(a-48)=a+1$. At 3 the cost is 11.
Each $r\in J$ receives its missing unit from $h_r+1$ and no other member
of $V$ receives any new valuation. The initial components give zero
valuation at every $s\in V\setminus(B\cup\{3\})$, by the closure of
$B$ and the choice of the seed. This proves all the asserted equalities.
The unique prime outside $K$ that is two modulo three is 137.

The omitted global requirement is visible at a prime of
$(2^p+1)/3$. Such a prime exists, is different from 3, and has
multiplicative order $2p$ for 2. It therefore exceeds both $\max V$ and
every element of $B$, and is at most $2^a+1$. It divides the seed but
does not divide the constructed $n$. Thus these witnesses distinguish
the fixed-target tests from full unitary perfection. They do not impose
the global residue condition on the prime factors of the entire seed.
[Dirichlet's
theorem, MIT 18.785, Lecture 18, §18.4](https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/mit18_785f21_lec18.pdf)
