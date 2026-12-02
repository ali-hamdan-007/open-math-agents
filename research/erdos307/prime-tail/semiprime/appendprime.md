# Appending one prime to a fixed side

Let \(A\) be a fixed nonempty set of primes, with \(P=\prod_{a\in A}a\) and \(N=\sum_{a\in A}P/a\). Adjoin a prime \(p\) to \(A\) and seek a finite prime set \(B\) whose reciprocal sum is the inverse of the new sum on the \(A\) side. For \(Q=\prod_{q\in B}q\) and \(S=\sum_{q\in B}Q/q\), the exact equations are
\[
Q=Np+P,\qquad S=Pp.
\]
Each reciprocal-sum fraction is reduced because its numerator is nonzero modulo every prime in its denominator. Consequently the two equations are necessary and sufficient for the inverse relation. Eliminating \(p\) gives
\[
P Q-N S=P^2,\qquad p=(Q-P)/N.
\]
The latter quotient must be a prime outside \(A\). Each prime in \(B\) avoids \(NP\), since \(\gcd(N,P)=1\) and \(p\) is outside \(A\). If \(p\mid Q\), then \(p\mid P\), so the prime \(p\) also lies outside \(B\).

## Exact closure of a specified prefix

Write \(R=\prod_{q\in C}q\) and \(T=\sum_{q\in C}R/q\) for a specified subset \(C\) of \(B\). Put \(d=PR-NT\) and \(E=NR\). A viable prefix has \(d>0\), since the full sum is strictly below \(P/N\). Adding one prime requires \(q=(E+P^2)/d\). Adding two primes requires
\[
(dq-E)(dr-E)=E^2+dP^2 .
\]
Both factors are positive, as \(dqr=E(q+r)+P^2\). Enumerating positive divisor pairs and recovering \(q,r\) gives all candidates. Check distinctness, ordering if the prefix is sorted, and the primality and disjointness conditions on \(p\). Applied to the largest \(q\), the one-prime formula also gives \(q\le NQ/q+P^2\), hence
\[
q\le \frac12\bigl(P^2+\sqrt{P^4+4NQ}\bigr).
\]
These stop branches with a prescribed remaining count of one or two.

## Reciprocal sum under a product budget

For an increasing list of eligible primes \(q_1,q_2,\ldots\), let \(h\) be the largest integer with \(\prod_{i=1}^h q_i\le X\). Then the greatest reciprocal sum of any finite eligible prime set with product at most \(X\) is exactly \(\sum_{i=1}^h1/q_i\). The \(i\)-th prime of any such set is at least \(q_i\), so any such set has at most \(h\) terms and at most the stated sum. The initial segment attains the bound. Substituting \(X=Np+P\) gives an exact filter for \(p\) or for an interval of candidates, even with unrestricted \(|B|\).

For a two-prime side \(\{a,p\}\) with \(a<p\), use all primes in the bound. If \(t\) is the last affordable prime under budget \(X\), then \(\vartheta(t)\le\log X<\vartheta(t)+\log t'\), where \(t'\) is the next prime. The prime number theorem gives \(t\sim\log X\), and Mertens's theorem for primes gives maximum mass \(\log\log\log X+M+o(1)\), where \(M\) is the prime Meissel–Mertens constant. Here \(X=a+p\) and the required mass is \(ap/(a+p)\ge a/2\). This first forces \(\log\log\log p\ge a/2-M-o(1)\) along any sequence of witnesses with \(a\to\infty\), since \(p<X<2p\). It follows that \(a^2/(a+p)=o(1)\), and reinserting the exact mass yields
\[
\log\log\log p\ge a-M-o(1).
\]
Thus the larger prime on a two-prime side has a triple-exponential necessary scale in the smaller prime. The same argument using the first \(|B|\) primes, whose last prime has size \(|B|^{1+o(1)}\), gives \(\log\log |B|\ge a-M-o(1)\).

For fixed \(A\), if every prime on the \(B\) side exceeds \(Y\), then \(Q>Y\), so \(p\to\infty\) along any such sequence with \(Y\to\infty\). The required mass is \(P/N-o(1)\). The product-budget bound implies that the last affordable prime \(t\) above \(Y\) satisfies
\[
P/N-o(1)\le \sum_{Y<q\le t}1/q
   =\log\log t-\log\log Y+o(1).
\]
Excluding the fixed primes of \(NP\) is automatic for large \(Y\). Hence \(t\ge Y^{\exp(P/N)-o(1)}\). The primorial of the interval has logarithm \(\vartheta(t)-\vartheta(Y)=(1+o(1))t\) since \(t/Y\to\infty\). As \(Q=Np+P\), this yields
\[
\log p \ge Y^{\exp(P/N)-o(1)}.
\]

As \(p\) grows for fixed \(A\), the budget-only upper bound on mass diverges while the required mass tends to \(P/N\). The bound therefore gives no upper cutoff on \(p\). The remaining arithmetic condition is the fixed positive defect \(PQ-NS=P^2\) for squarefree \(Q\), with \((Q-P)/N\) prime. Even for \(A=\{a\}\) the defect is \(aQ-S=a^2\). The derivations here leave the number of prime factors of \(Q\) unrestricted.

## Exact bound when the two-prime side contains 2

Take \(A=\{2\}\). Here \(Q=p+2\) is odd, so every prime in \(B\) is odd. Starting at \(p\ge3\), the required mass \(2p/(p+2)\) is at least \(6/5\). Exactly 17 initial odd primes are needed to reach \(6/5\), the last being 61. Let \(R_1\) be their product. This first implies \(p\ge R_1-2\). Using this new lower bound, the mass is at least \(2(R_1-2)/R_1\). Exactly 1,412 initial odd primes are needed to reach this threshold, the last being 11,789. Consequently
\[
|B|\ge 1412,\qquad
p\ge \prod_{3\le q\le11789, q \mathrm{prime}}q-2>10^{5038}.
\]
These threshold comparisons and the decimal bound can be verified with the companion script. Parity is consistent since the numerator \(S=2p\) is even and also congruent to \(|B|\) modulo 2.

The same uniform bounds hold for all two-prime sides. If \(3\le a<p\le15\), then \(Q=a+p\le30\), and the greatest mass with that product budget is \(1/2+1/3+1/5=31/30\), below \(ap/(a+p)\ge15/8\). Thus if \(a\ge3\), then \(p\ge17\), and \(ap/(a+p)\ge51/20\). The sum of the first 1,413 primes equals \(1/2\) plus the sum of the first 1,412 odd primes, and is less than \(51/20\) by the exact comparison in the script. Therefore \(|B|\ge1414\) in this case. In particular \(Q\) is at least twice the product of the first 1,412 odd primes, so \(p>Q/2>10^{5038}\).

## Eliminating the least permitted cardinality when the fixed prime is 2

Continue with \(A=\{2\}\) and suppose \(|B|=m=1412\). Write \(q_i\) for the \(i\)-th odd prime, \(L=2(R_1-2)/R_1\) for the verified lower bound on the opposite reciprocal sum, and \(D=\sum_{i=1}^m1/q_i-L\). If \(q_i\) with \(i\le m\) were absent, the best reciprocal sum of \(m\) odd primes without it would be \(\sum_{j=1}^m1/q_j-1/q_i+1/q_{m+1}\). Thus every \(q_i\) satisfying \(1/q_i-1/q_{m+1}>D\) is mandatory. Also the largest prime in \(B\) is at most \((1/q_m-D)^{-1}\), because the other \(m-1\) reciprocal terms sum to at most \(\sum_{i=1}^{m-1}1/q_i\).

The companion verifier finds 1,174 mandatory primes through 9,479 and a largest-prime bound of 15,592. Write \(R\) for the mandatory product and \(T\) for its reciprocal-sum numerator. If \(U\) is the product of the 238 remaining primes and \(V\) their reciprocal-sum numerator, then \(Q=RU\) and \(S=TU+RV\). Reducing \(2Q-S=4\) modulo \(R\) gives
\[
U\equiv -4T^{-1}\pmod R.
\]
The inverse exists because \(R\) is squarefree and \(T\) is coprime to every prime dividing \(R\). In the exact computation, \(15592^{238}\) has 3,315 bits, the least positive residue has 13,560 bits, and \(R\) has 13,561 bits. Therefore no \(U\) with \(1\le U\le15592^{238}\) satisfies the congruence. Parity then gives \(|B|\ge1414\) when \(A=\{2\}\), matching the count bound for a two-prime side with both primes odd. For \(m=1414\) the largest-prime bound in this argument is unavailable, since the first \(m-1\) odd primes already have reciprocal sum greater than 2.

For comparison, the known parity condition in the even-semiprime case can be refined by writing \(k=\#\{q\in B:q\equiv3\pmod4\}\). The defect implies \(S/Q\equiv2\pmod4\), so \(m-2k\equiv2\pmod4\), and \(p=Q-2\equiv(-1)^k-2\pmod4\). Modulo 8 it gives \(\sum_{q\in B}q\equiv6\pmod8\), since \(S/Q=2-4/Q\) and every odd residue is its own inverse modulo 8. Those low-modulus conditions permit even \(m=1412\); the mandatory product obstruction uses all forced prime moduli at once.

## Comparison with prior bounds

Kovič's Proposition 16 excludes both members of a nontrivial arithmetic-derivative two-cycle being semiprime, and Proposition 17 requires the smaller odd member to have at least nine prime factors. The latter already uses an initial-prime reciprocal-mass estimate. The conditional semiprime bound here uses the reciprocal mass of the exact shape \(Q=a+p\), iterates the product-budget estimate, and adds a forced-product congruence. The public Bonfioli repository's October 2026 README reports a general bound of 61 total primes and smaller member exceeding \(5.89\times10^{58}\). Its “pair sector” concerns support at a global cardinality level. The 1,414-prime bound here is conditional on one side containing exactly two primes and does not strengthen the general lower bound.

- [Kovič, The Arithmetic Derivative and Antiderivative, JIS 15 (2012), Propositions 16–17](https://www.maths.tcd.ie/EMIS/journals/JIS/VOL15/Kovic/kovic4.pdf)
- [Bonfioli, Erdős 307 paper repository](https://github.com/ElVec1o/erdos307/blob/main/README.md)
