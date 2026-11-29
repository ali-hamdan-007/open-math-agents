# Power substitutions and the predecessor factors

Write \(F(t)=A t^D\), \(n=F(t)-1\), and \(F(t)/j=B_j(t)^{d_j}\),
where \(B_j(t)=C_j t^{D/d_j}\) and \(C_j\) is a positive integer. Keep
\(A,D,d_j\) fixed and set \(t=s^\ell\) for \(\ell\ge1\). Define
\[
L_j=\ell D/d_j,\qquad E_j=\gcd_q v_q(C_j),\qquad g_j=\gcd(L_j,E_j).
\]
Here \(E_j=0\) if \(C_j=1\). The substituted predecessor is reducible
over \(\mathbb Q\) exactly when \(g_j>1\). With \(K_j=C_j^{1/g_j}\),
\[
C_j s^{L_j}-1=\prod_{a\mid g_j}\Phi_a(K_j s^{L_j/g_j}).
\]
The \(a=1\) factor is irreducible. Every irreducible factor has degree a
multiple of \(L_j/g_j\). Indeed the roots all have modulus
\(C_j^{-1/L_j}\), so the absolute value of the constant coefficient of
any monic rational factor of degree \(k\) is \(C_j^{-k/L_j}\in\mathbb Q\).
Taking valuations gives \(L_j\mid k v_q(C_j)\) for every \(q\), hence
\(L_j/g_j\mid k\). The displayed \(a=1\) factor attains that lower bound.
When \(g_j>1\), at least one other nonconstant factor occurs.

Let \(G_j=\gcd_q v_q(A/j)=d_jE_j\). The effective power in the full
window term is \(d_jg_j=\gcd(\ell D,G_j)\). Applying
\(|\Phi_a(x)|\le(x+1)^{\varphi(a)}\) and monotonicity of \(\varphi\)
along divisibility gives
\[
P^+(B_j(s^\ell)-1)\ll n^{\varphi(g_j)/(d_jg_j)},\qquad
P^+(F(s^\ell)-j)\ll n^{\varphi(d_jg_j)/(d_jg_j)}.
\]
An individual cyclotomic composition can split further. An upper bound
that takes the maximum of irreducible factor sizes has exponent at least
\(1/(d_jg_j)\), from the irreducible \(a=1\) factor. This concerns the
factor-size argument and gives no numerical lower bound on largest
prime factors of particular values.

For a general fixed coefficient, the largest \(g_j\) on each branch
with \(E_j>0\) is \(E_j\), attained simultaneously by choosing \(\ell\)
divisible by each positive \(E_j\). If \(E_j=0\), then \(g_j=L_j\).
On a branch with \(E_j>0\), a substitution creates a first split
exactly when \(\gcd(D/d_j,E_j)=1\) and \(\gcd(\ell,E_j)>1\). It increases
the splitting index exactly when some prime \(r\mid\ell\) satisfies
\(v_r(E_j)>v_r(D/d_j)\). The displayed predecessor bound strictly
beats \(1/(d_j+1)\) exactly when
\[
(d_j+1)\varphi(g_j)<d_jg_j.
\]
For \(d_j>1\), an even \(g_j\) suffices. For example, a split with
\(d_j=2,g_j=3\) only gives equality in this bound.

## Fixed coefficient of the existing construction

The carry construction uses \(A=M_0Q^D\), with \(M_0\) supported on
primes at most \(h\) and \(Q\) the product of primes through
\(U=(2hD)^2\). There is a prime \(q\in(h,U]\) by Bertrand's postulate
for \(h\ge2\), and \(q=2\) works for \(h=1\). At this prime
\(v_q(A/j)=D\) for all \(j\). Thus \(d_j\mid G_j\mid D\) and
\(g_j=G_j/d_j\) for every \(\ell\). A predecessor splits after the
substitution precisely when it already splits before the substitution.
The direct cyclotomic bound and the normalized degree of the
irreducible \(a=1\) factor are independent of \(\ell\). The window
bound \(P^+(W_h(n))\ll n^{\max_j\varphi(G_j)/G_j}\) is already available
at \(\ell=1\), and its exponent is at most the original
\(\max_j\varphi(d_j)/d_j\) since \(d_j\mid G_j\).

When the \(d_j\) are pairwise coprime, for each prime power
\(r^k\mid D\) there is a unique \(i\) such that \(r^k\mid d_i\).
Then \(r^k\mid G_j\) exactly when \(i/j\) is a rational \(r^k\)-th
power. All valuations of \(A/i\) are divisible by \(r^k\), so the
divisibility for valuations of \(A/j\) is equivalent to that for
valuations of \(i/j\). No prime \(r>\log_2 h\) can create a split at
a second offset, since the reduced numerator and denominator of a
nontrivial rational \(r\)-th power cannot both be less than \(2^r\).
Choosing every degree prime above \(\log_2 h\) makes all predecessors
irreducible. Deleting finitely many primes preserves the divergence
of the reciprocal prime sum used to make \(\max_j\varphi(d_j)/d_j\)
arbitrarily small.

For every \(h\ge2\) at least two predecessors stay irreducible even
with no extra restriction on degree primes. Every prime offset \(p>h/4\)
has no distinct partner \(i\) for which \(i/p\) is a rational \(r\)-th
power for any \(r\ge2\). If \(p\nmid i\), the ratio has \(p\)-valuation
\(-1\). If \(p\mid i\), then \(i/p>1\) would have to be an integer
\(r\)-th power, so \(i\ge4p>h\). For \(h\ge8\), apply Bertrand to
\(\lfloor h/4\rfloor\) and \(\lfloor h/2\rfloor\) to find two such
prime offsets in disjoint intervals. For \(3\le h\le7\), use \(2,3\).
For \(h=2\), both offsets have no distinct partner with a perfect-power
ratio.

The two-branch progression obstruction therefore survives. With \(s\)
of scale \(S\), put \(N=\ell D\) and take two unsplit offsets \(i,j\).
By the cofactor size argument, beating the target \(1/(d_i+1)\) in
\(n\) by a strict power requires removing a prime-power product of
exponent strictly greater than \(N/(d_i(d_i+1))\) in \(S\). The same
holds at \(j\). These thresholds sum to at least one, since
\(d_id_j\mid N\) and
\[
\frac{d_j}{d_i+1}+\frac{d_i}{d_j+1}-1
=\frac{(d_i-d_j)^2+d_i d_j-1}{(d_i+1)(d_j+1)}\ge0.
\]
Strict exponents make even the divisibility modulus exceed \(S\) by
a power for a single progression. Deterministic carry digits raise
the cost. The argument leaves open methods that sample many acceptable
classes or prove extra smoothness of unsplit polynomial values.

The preceding carry argument may be applied with degree \(N\). To
prepay additional primes through \((2hN)^2\), restrict \(s\) to
multiples of a fixed integer divisible by these primes to sufficient
powers. This multiplies \(C_j\) by an \(L_j\)-th power and preserves
\(g_j\). The argument gives a cutoff exponent below \(1/(NR)\). The
irreducible predecessor factor prevents the polynomial size bound
from going below \(1/D\) in the anchored family.

Run python3 check.py to reproduce check.txt.

## Distinct extension with constant scaling before the power

Now allow \(t=c s^\ell\), with \(c\) a freely chosen positive integer.
For prescribed effective degrees \(a_j\) with \(d_j\mid a_j\mid
N=\ell D\), there exists a choice of \(c\) making
\(F(cs^\ell)/j\) an \(a_j\)-th power in \(\mathbb Z[s]\) at every
offset exactly under the following conditions. Put
\[
b_j=\gcd(D,a_j),\qquad u_j=a_j/b_j.
\]
First, \(b_j\mid v_q(A/j)\) for every \(j\) and every prime \(q\).
Second, for each \(q\) the residues
\[
x_{q,j}\equiv
-\bigl(D/b_j\bigr)^{-1} v_q(A/j)/b_j\pmod{u_j}
\]
agree pairwise modulo \(\gcd(u_i,u_j)\). A residue modulo \(1\)
is vacuous. Indeed the degree condition on \(s\) is \(a_j\mid N\),
and the condition on the coefficient is
\(D v_q(c)\equiv -v_q(A/j)\pmod{a_j}\). Dividing by \(b_j\) gives
the displayed residue because \(\gcd(D/b_j,u_j)=1\).
The generalized CRT solves these conditions for each prime \(q\)
separately. Choose a nonnegative representative and use valuation
zero at all primes outside the finite support of \(A\), which
contains the support of every \(j\).

In particular, for one branch let \(g_j^0=\gcd(\ell D,G_j)/d_j\)
be the pure-power split index. A choice of \(c\) strictly increases
that index exactly when there is a prime power \(r^k\) dividing
\(N\), with \(k>v_r(d_jg_j^0)\), and
\[
r^{\min(k,v_r(D))}\mid G_j.
\]
Necessity follows by applying the coefficient congruence for this
prime power of the resulting effective degree. For sufficiency,
impose both \(d_j g_j^0\) and \(r^k\) at the branch by taking their
least common multiple as \(a_j\). The local compatibility condition
holds because the valuation of its gcd with \(D\) is the maximum
of the two relevant valuations, each permitted by \(G_j\).

The anchored construction admits arbitrarily large simultaneous
gains in the split indices once \(c\) may vary. Choose pairwise
coprime integers \(w_j\), all coprime to \(D\), and take \(\ell\)
divisible by their product and \(a_j=d_jw_j\). Then \(b_j=d_j\)
and \(u_j=w_j\), so both conditions hold automatically. Each
\(w_j\) can be a product of fresh primes with
\(\varphi(w_j)/w_j\) as small as desired. This gives the same
cyclotomic smoothness improvement as replacing the original degrees
by \(d_jw_j\). It can also make every individual predecessor bound
strictly beat \(1/(d_j+1)\), since the resulting split index is a
multiple of \(w_j\) and \(\varphi(g_j)/g_j\le\varphi(w_j)/w_j\).
The scale of the carry estimate is still degree \(N\). Since every
nonconstant polynomial has an irreducible factor of degree at least
one, bounding factor sizes cannot force all prime divisors into the
carry range of exponent below \(1/(NR)\).
