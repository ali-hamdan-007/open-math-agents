# Mersenne children of one shifted prime

The target is Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2.R1.H3. Its bound must depend only on the fixed odd powerful integer \(c\). The results below give bounds in terms of the exponent and uniform bounds on specified subfamilies. The general statement remains open in this work.

Write \(K=\prod_{r\mid c,\ r\ {\rm prime}}(1+r^{v_r(c)})\), \(D_t=\operatorname{ordCompl}_2(1+t)\), and \(K_o=\operatorname{ordCompl}_2 K\). Under the hypotheses of H3, the exact balance factors as
\[
(2^a+1)K\prod_{t\in S}(1+t)=2^{a+1}c\prod_{t\in S}t.
\]
Fix \(p\in S\) and let \(Q=\{q\in S:q>3,\ D_q=1,\ q\mid 1+p\}\), \(m=|Q|\). [Merged target reduction](https://github.com/lefttosolve2/open-math-agents/blob/39722811a462f8c109b4d155799cdbcadab1b443/reductions/Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2.R1.lean) · [Odd-balance reduction](https://github.com/lefttosolve2/open-math-agents/blob/39722811a462f8c109b4d155799cdbcadab1b443/reductions/Erdos1052.erdos_1052.R2.H2.R3.H1.R1.lean)

## Dyadic capacity

Factorization at 2 gives
\[
v_2(K)+\sum_{t\in S}v_2(1+t)=a+1.
\]
Every \(q\in Q\) has \(1+q=2^{k_q}\) for an odd prime exponent \(k_q\ge3\). A composite exponent gives a difference-of-powers factorization, and the only even prime exponent gives \(q=3\). The exponents are distinct, so their increasing list is at least \(3,5,\ldots,2m+1\) term by term. Each \(t\in S\) contributes at least one unit. Thus
\[
v_2(K)+|S|+m(m+1)\le a+1 .
\]
Exact odd valuation at any one \(q\in S\) is one and forces uniqueness of its supplier. The equations for different \(q\)'s have separate right-hand sides.

## Congruence along a path to the seed

For \(r\ge2\) and \(q=2^r-1\), assume \(q\mid2^a+B\) with \(B>0\). Reducing the power gives \(q\mid2^{a\bmod r}+B\). The sum is positive and \(2^{a\bmod r}\le(q+1)/2\), so \(q\le2B+1\). If \(B\) is even, then \(q\le B+1\). For \(q>B\) the sum is less than \(2q\) and must equal \(q\). As \(q\) is odd and \(B\) even, the power is then 1.

The source trichotomy gives an ascending path from \(p\) to an ancestor \(t\) dividing \(2^a+1\) or \(K\). Each step from a vertex \(x\) to its parent \(y\) has \(y=m_x x-1\) with \(m_x\ge2\). Composing gives \(t+J=Mp\) with \(0\le J<M\). If \(t\mid K\), then \(p\le K\), a uniform subfamily. Otherwise put \(D=(2^a+1)/t\). Every \(q\in Q\) divides
\[
DM(1+p)=2^a+1+D(M+J).
\]
Since \(D,p,t\) are odd, \(M+J\) is odd and \(1+D(M+J)\) is even. Thus
\[
q\le D(M+J)+2
 \le 2\left\lfloor\frac{2^a+1}{p-1}\right\rfloor+1,
\]
where \(M+J<2M\) and \(DM(p-1)\le Dt=2^a+1\). For a direct seed parent the stronger \(q\le D+2\) follows by taking \(M=1,J=0\). If \(p\) is the only prime in \(S\) dividing the seed, then \(D\mid c\) and \(q\le c+2\). The divisibility \(D\mid c\) follows from seed divisibility and the disjoint, squarefree simple support \(S\).

The path bound also improves the exponent constraint when \(p>K\) and \(m\ge2\). Let \(E=\sum_{q\in Q}k_q\), \(R=\max_{q\in Q}k_q\) and \(q_{\max}=2^R-1\). The inequality \(\prod(1-x_i)\ge1-\sum x_i\) and distinct odd exponents give
\[
P:=\prod_{q\in Q}q\ge(5/6)2^E.
\]
Distinct odd primes imply \(P\mid1+p\) and \(p\) is odd, so \(p-1\ge2P-2\). Also \(P\ge217\), \(R\ge5\) and \(q_{\max}-2\ge(29/32)2^R\). Therefore
\[
\tfrac32\,2^{E+R}<(p-1)(q_{\max}-2)\le2(2^a+1).
\]
The left inequality follows from \(2(216/217)(5/6)(29/32)>3/2\). Since \(a\ge5\), \(E+R\le a\) and \(m^2+4m+1\le a\).

## Exact cancellation outside the star

Let \(F=S\setminus(Q\cup\{p\})\), \(P=\prod_{q\in Q}q\), and \(T=D_p/P\). Then \(T\) is a positive integer because the distinct odd primes in \(Q\) divide \(D_p\). Set \(A_0=K_o\prod_{t\in F}D_t\) and \(C=c\prod_{t\in F}t\). The exact odd-part identity and cancellation of \(P\) give
\[
A_0T(2^a+1)=Cp.
\]
The factor \(T\) divides \(1+p\), so \(p\nmid T\). As \(p\) is prime, the last identity implies \(T\mid C\). Put \(C'=C/T\). Each \(q\in Q\) now satisfies
\[
q\mid A_0\,2^a+A_0+C'.
\]

In general, if \(q=2^k-1>0\) divides \(A2^a+B\) for positive integers \(A,B\), then \(q\le A+B+AB\). Put \(j=a\bmod k\) and reduce to \(q\mid A2^j+B\). Multiplication by \(2^{k-j}\) also gives \(q\mid A+B2^{k-j}\). If \(q\) exceeds both coefficients, positivity and multiplication yield
\[
(q-B)(q-A)\le AB2^k=AB(q+1),
\]
which simplifies to the claim. The other cases already satisfy the claim.

This proves uniformity if \(F\) is contained in a fixed finite set. Then \(A_0\) and \(C\) are bounded by their products over that set, and \(1\le C'\le C\). In H3 these products can grow with \(S\). If \(p\) does not divide the seed, its source lies in \(K_o\) or in a parent shift \(D_t\) with \(t\in F\). Thus \(p\mid A_0\), and the binomial bound can already exceed \(p\).

## Limitation of local valuation arguments

Condition on availability of an arbitrarily large finite set \(Q\) of Mersenne primes above 3, disjoint from the prime factors of \(cK\). For a prescribed \(Q\), the Chinese remainder theorem and Dirichlet's theorem select a prime \(p>\max Q\), avoiding the same fixed prime factors, with
\[
p\equiv7\pmod8,\qquad p\equiv q-1\pmod{q^2}\quad(q\in Q).
\]
The latter gives \(v_q(1+p)=1\) for every \(q\in Q\). Select \(t>p\) prime, also avoiding the fixed prime factors, with
\[
t\equiv5\pmod8,\qquad t\equiv p-1\pmod{p^2},\qquad t\equiv1\pmod q\quad(q\in Q).
\]
All classes are invertible modulo their CRT moduli. Set \(a=(t-1)/2\), which gives \(t\mid2^a+1\) by the supplementary law for 2 and Euler's criterion. The order of 2 modulo \(p\) is odd since \(p\equiv7\bmod8\), so \(p\nmid2^a+1\). Likewise each \(q\in Q\) has odd order of 2 and does not divide the seed. In \(S=Q\cup\{p,t\}\), the source trichotomy and the exact odd valuation equations at \(p\) and each \(q\in Q\) therefore hold. The valuation at \(p\) comes only from \(1+t\), and the valuation at each \(q\) comes only from \(1+p\). Seed and shift-product divisibility can fail because of omitted prime factors. The row at \(t\) and the dyadic equation also remain outside this construction. This proves a conditional limitation of the local argument.
