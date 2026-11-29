# A uniform bound for the paired Fermat-source index

Under the exact hypotheses of the paired-source H2, \(k<2^{105}\). Thus
\(K=2^{105}\) witnesses its existential conclusion. The argument uses one
finite exclusion with exact rational arithmetic. It does not need the
primality of the lifted Fermat number or any index bans except 4 and 6.

## Normalized support

Put \(a=2^k-1,\ X=2^a+1,\ R=6561/4096\). The published normalization
gives a finite set \(Q\) of odd primes different from 3, containing
5, 11, 19 and 31, disjoint from \(\{3,7,17,67,83,331,661\}\), with
\[
 X\,8192\prod_{p\in Q}(p+1)=2^{a+1}6561\prod_{p\in Q}p.
\]
In particular, every ordinary prime — a prime other than 2 or 3 — in
the binary source \(X\) or a successor \(p+1\) occurs precisely once
among these factors, has exponent one and belongs to \(Q\). Each negative
vertex \(p\equiv2\pmod3\) costs at least one in
\(C=\sum_{p\in Q}v_3(p+1)=8-v_3(X)\).
These are consequences of prime factorization. The upstream Lean source
provides the normalization, the four inclusions and the mod-eight source
lemma in its stripped-support and paired-source theorems.
[Upstream source](upstream_reduction.lean)

Every ordinary prime \(r\mid X\) is 1 or 3 modulo eight. Indeed
\((-2)^a=1\bmod r\); its odd order divides the odd part of \(r-1\), hence
\(-2\) is a square modulo \(r\). The quadratic character of \(-2\) gives
the asserted classes. Such an \(r\) will be called a binary root.

## Counting squarefree divisors of the exponent

For squarefree \(d>1\) dividing \(a\), let \(B_d=\Phi_{2d}(2)\). The
product of the blocks for all divisors of \(a\) equals \(X\), including
\(B_1=3\). Each \(B_d>1\), as all complex primitive roots \(\zeta\) in
its product satisfy \(|2-\zeta|>1\). Möbius inversion gives
\[
 B_d=\prod_{e\mid d}(2^e+1)^{\mu(d/e)}\equiv3\pmod8.
\]
Indeed the factors with \(e>1\) are one modulo eight; \(e=1\) contributes
\(3^{\pm1}=3\bmod8\). For odd \(k\), \(3\nmid a\) and \(v_3(X)=1\).
For even \(k=2h\), the bans \(4\nmid k\), \(6\nmid k\) imply \(h\) is odd
and \(3\nmid h\). Then \(v_3(a)=1\) and \(v_3(X)=2\), by elementary
lifting at 3. These valuations are exhausted by \(B_1=3\) and, for even
\(k\), \(B_3=\Phi_6(2)=3\). All remaining blocks are 3-free and pairwise
coprime by ordinary source simplicity.

Each remaining squarefree block forces a distinct negative vertex other
than 5. If it has a negative prime factor, choose that binary root. If
all its factors are positive modulo three, it must have a prime factor
\(r\equiv3\bmod8\), because the block is three modulo eight and all
source primes are one or three modulo eight. This gives
\(r\equiv19\bmod24\). The odd integer \((r+1)/4\equiv2\bmod3\) has a
negative prime divisor; choose it. Direct choices are distinct by block
coprimality, indirect choices by uniqueness of successor supply, and
the two types cannot overlap by source separation. The direct choice
cannot be 5 since \(a\) is odd. For an indirect choice to be 5, its
supplier would have to be 19, already the unique supplier of 5. But
the order of \(-2\) modulo 19 is 9, and \(9\nmid a\) in either parity case.

For even \(k\), write \(a=3u\). There are
\(2^{1+\omega(u)}-2\) squarefree blocks after omitting \(1,3\). At most
five negative vertices besides 5 are available because \(C=6\).
It follows that \(\omega(u)\le1\). However
\(u=(2^h-1)((2^h+1)/3)\) is a product of two coprime odd integers
greater than one. Consequently every admissible \(k>59\) is odd.
For odd \(k\), \(C=7\) and the same counting gives
\(2^{\omega(a)}-1\le6\), so \(\omega(a)\le2\).

## Index shapes and sizes of all binary roots

Write \(M_j=2^j-1\). If \(j\ge3\) and \(M_j=b^e\) is a power of one prime,
then \(e\) is odd since \(M_j=7\bmod8\). If \(e>1\), the odd integer
\((b^e+1)/(b+1)>1\) divides \(2^j\), impossible. Hence \(M_j\) is prime.

Suppose distinct odd primes \(t<s\) both divide \(k\). The factors
\(M_t,M_s\) of \(a\) are coprime because
\(\gcd(2^s-1,2^t-1)=2^{\gcd(s,t)}-1=1\). Since \(\omega(a)\le2\),
both are prime powers and therefore primes. They are all the primes of
\(M_{ts}\). Lifting at these odd primes gives
\[
 v_{M_t}(M_{ts})=1+v_{M_t}(s),\qquad
 v_{M_s}(M_{ts})=1+v_{M_s}(t)=1.
\]
Thus \(M_{ts}\le sM_tM_s\). But \(ts-t-s\ge s\) for \(t\ge3,s\ge5\),
so \(2^{ts}-1>s(2^t-1)(2^s-1)\), a contradiction.

If \(p^3\mid k\), the three integers
\(M_p,\ M_{p^2}/M_p,\ M_{p^3}/M_{p^2}\) are pairwise coprime and exceed
one. A common prime of an earlier block and a later quotient would divide
\(p\), since the later quotient is a sum of \(p\) powers of a base that
is one modulo the earlier prime. Fermat's theorem gives
\(M_{p^3}\equiv1\bmod p\), excluding that prime. This contradicts
\(\omega(a)\le2\). Hence \(k=p\) or \(p^2\), with \(p\) an odd prime.

For every prime \(q\mid a\), one has \(q\ge2k+1\). When \(k=p\), the
order of 2 modulo \(q\) equals \(k\), and \(q-1\) is an even multiple
of the odd \(k\). For \(k=p^2\), the two coprime, nontrivial factors
\(M_p,M_{p^2}/M_p\) and \(\omega(a)\le2\) imply that \(M_p\) is a prime
power, hence prime. Thus either \(q=M_p\) or the order of 2 modulo \(q\)
is \(p^2=k\). In the first case \(p\ge11\) since \(k>59\), and
\(2^p-1\ge2p^2+1\), by induction from \(p=11\).

For each ordinary \(r\mid X\), the order of \(-2\) modulo \(r\) is a
nontrivial odd divisor of \(a\), since order one would imply \(r=3\).
Choose a prime \(q\) dividing that order. The odd \(q\) divides the
even integer \(r-1\), hence \(r\ge2q+1\ge4k+3\).

## Deleting the paired roots

Delete the two distinct negative roots \(z,w\) to form \(T\).
Source separation preserves ordinary successor closure, uniqueness and
simplicity in \(T\). The four fixed primes remain by the size assumptions.
The cost is at most five. With \(P(U)=\prod_{r\in U}(1+1/r)\), exact
normalization gives
\[
 P(T)=R(1+2^{-a})^{-1}(1+1/z)^{-1}(1+1/w)^{-1}.
\]
The elementary product inequality
\(1-\prod_i(1+x_i)^{-1}\le\sum_i x_i\), for \(x_i\ge0\), follows by
induction. Since \(2^a\ge16k\) for \(k>59\) and each removed root is
at least \(4k+3\),
\[
 0<R-P(T)<\frac{9R}{16k}=\frac{59049}{65536k}<\frac1k.
\]
Thus \(k\ge2^{105}\) gives a closed cost-five support with
\(R-2^{-105}\le P(T)\le R\).

## Exact finite exclusion

The standalone [checker](../sieve/verify-e11-final-cost-five.py) excludes precisely
the support conditions in the preceding paragraph. It closes **2,036,753
nodes**, with **1,018,377 strict upper-bound leaves**. The saved [output](../sieve/e11-final-cost-five-clean.log)
gives the two counts. Run with Python 3 and assertions enabled.

At a node, the established vertices are \(K\), their product is \(P(K)\),
and \(L\) bounds every unseen prime from below. If another prime \(u\)
occurs, \(P(K)(1+1/u)\le R\), giving the further lower bound
\(u\ge\lceil P(K)/(R-P(K))\rceil\). Equality \(P(K)=R\) raises an error;
it never occurs. The remaining cost is \(t\).

Within the unseen set, let each vertex with an unseen ordinary child
select one. These edges form disjoint chains, since ordinary suppliers
are unique and children decrease. For \(b(x)=(x+1)/(x-1)\), a chain
whose least vertex is \(x\) contributes at most \(b(x)\): the next
larger vertex \(y\) has \(y\ge2x-1\), and
\((1+1/x)b(2x-1)=b(x)\). Every least chain vertex has
\(x+1=2^e3^j\prod_{v\in W}v\), where \(e\ge1,\ 0\le j\le t\), and
\(W\) is a subset of the known vertices that divide no known successor.

The checker enumerates this form up to an adaptive ceiling \(D\le2^{175}\).
For \(W\ne\varnothing\), group endpoints by their least \(v\in W\); each
such group may occur only once. For \(W=\varnothing,j>0\), at most \(t\)
chains occur. In each group use the largest compatible \(b(x)\), including
the possibility \(x\ge L'=\max(L,D+1)\). Finally, \(W=\varnothing,j=0\)
gives Mersenne endpoints. For the omitted Mersenne exponents,
\(m=2^{\lfloor\log_2 L'\rfloor+1}\) bounds \(x+1\) from below. Their
combined caps are at most \(m/(m-4)\), since
\(\sum_{2^e\ge m}2/2^e=4/m\) and
\(b(2^e-1)=(1-2/2^e)^{-1}\). Multiplying every group cap by \(P(K)\)
overestimates the full support. Every primality rejection uses a divisor
or a compositeness witness. Accepting an extra composite can only enlarge
the possibilities.

If this upper bound is below \(R-2^{-105}\), the node closes. Otherwise
the least new member, if present, must have all ordinary children in \(K\).
Therefore the least enumerated candidate yields an exhaustive binary split:
if present, insert it in \(K\); otherwise skip it. Both children increase
the minimum beyond that candidate. A node without an enumerated candidate
and without a strict closing inequality raises an error. Thus the finite
enumeration cutoff imposes no upper bound on the actual support. All
comparisons use integers and rational numbers.

This proves \(k<2^{105}\). This is a mathematical proof with a replayable
exact calculation. A Lean proof of the whole cyclotomic argument and the
entire final finite tree is a separate formalization obligation.
