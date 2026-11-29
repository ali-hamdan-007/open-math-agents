# A prime index above \(2^{110}\) requires a Mersenne prime

Let \(k>2^{110}\) satisfy paired-source H2. Then \(k\) and \(a=2^k-1\)
are both primes. In the ordinary binary source \((2^a+1)/3\), exactly
two factors are two modulo three. One is 11 modulo 72 and the other is
41 modulo 72. Every other factor is one modulo 24.

The earlier composite-index bound and source classification appear in
[OddPrimeOnly.md](OddPrimeOnly.md). They give \(k=p\) prime, every ordinary
binary root greater than \(p\), exactly two negative roots \(z,w\), and
either \(a\) prime or \(a=qs\) with \(q,s\) distinct primes, both negative
modulo three. In the semiprime case the block \(\Phi_{2qs}(2)\) requires
a positive binary root \(r\equiv19\pmod{24}\).

## A sharper one-sided window

Write \(R=6561/4096\). Remove the two negative source roots and optionally
one other binary root, and call the remaining set \(T\). The exact balance
implies
\[
 P(T)=R(1+2^{-a})^{-1}\prod_{r\text{ removed}}(1+1/r)^{-1},
 \qquad P(T)=\prod_{u\in T}(1+1/u).
\]
For nonnegative \(x_i\), the inequality
\(1-\prod_i(1+x_i)^{-1}\le\sum_i x_i\) follows by induction from
\(1-(1+x)^{-1}\le x\). Since \(2^a>p>2^{110}\) and every removed root
is greater than \(p\), the true support satisfies
\[
 0 < R-P(T)<4R\,2^{-110}<2^{-105}.
\]
Successor closure, ordinary squarefreeness, uniqueness, the four inclusions
\(5,11,19,31\) and the seven exclusions survive these removals. The full
cost is seven and each of \(z,w\) costs at least one, so the remaining
ternary cost is at most five.

The exact integer search in [verify_tight_one_tip.py](verify_tight_one_tip.py)
excludes the resulting support predicate if even **one** negative vertex
different from 5 lacks a supplier in \(T\). It uses rational endpoints
\(R-2^{-105},R\), a candidate cutoff of \(2^{160}\), the dynamic tail
estimate and least-possible-prime split in
[verify_two_unsupplied.py](verify_two_unsupplied.py). With one designated
unsupplied vertex, the two exhaustive alternatives are a known vertex
ineligible as a successor factor, or a new vertex whose deletion preserves
ordinary closure, saves at least one ternary unit and costs at most
\(1+1/L\) in abundance, where \(L\) is the current minimum for new
vertices. The initial support is \(\{5,11,19,31\}\). There are **813,099
nodes and 406,550 strict rational upper-bound leaves**. No unresolved leaf
can be accepted by the checker. A second implementation with a different
adaptive cutoff independently closes 851,167 nodes and 425,584 leaves.
The cap on enumeration does not cap any
vertex of the true support. All omitted terms enter the tail bounds in
[EvenIndexBound.md](EvenIndexBound.md).

If any binary root supplied a negative ordinary child \(v\), delete its
parent along with \(z,w\). The vertex \(v\) remains unsupplied. It cannot
be 5, since 19 is already its unique supplier and 19 is not a binary root.
The finite certificate gives a contradiction. Thus no binary root
supplies even one negative child. In particular there is no binary root
19 modulo 24, since for such a root \(r\) the odd integer \((r+1)/4\) is
two modulo three and has a negative prime divisor. This excludes the
semiprime alternative, proving that the Mersenne number \(a\) is prime.

A positive binary root must now be one modulo 24, by the source congruence
one or three modulo eight. The full ordinary source is three modulo eight,
so exactly one of its two negative primes is three modulo eight, while the
other is one modulo eight. This gives the two asserted residues. The sum
of their dyadic valuations \(v_2(z+1)+v_2(w+1)\) is three, fixing
\(\sum_{u\in Q\setminus\{z,w\}}v_2(u+1)=2^k-16\).

An additional search uses the same one-sided window with cost at most
four, without requiring any unsupplied vertex. The primary checker
[verify_tight_cost_four.py](verify_tight_cost_four.py) closes 56,813
nodes and 28,407 leaves. A second implementation closes 59,773 nodes
and 29,887 leaves. Therefore deleting the two negative roots from the
cost-seven support must leave cost at least five. Both negative roots
have ternary valuation exactly one. Write \(z\equiv11\pmod{24}\) and
\(w\equiv17\pmod{24}\). Their successors have the forms \(12U\) and
\(6V\), respectively. Every ordinary factor in \(U,V\) is positive
modulo three, so \(U,V\equiv1\pmod3\). Combining these congruences
with their residues modulo 24 gives \(z\equiv11\pmod{72}\) and
\(w\equiv41\pmod{72}\).

This argument leaves open an unbounded sequence of simultaneous prime
values \(p,2^p-1,2^{2^p}+1\) with the unitary predecessor.

## A bound on every supplier of a negative vertex

The one-tip exclusion extends from source roots to all large suppliers.
Suppose an ordinary successor \(u\) supplies a negative ordinary vertex
\(v\), and \(u\ge2^{107}\). Follow the unique incoming edges from \(u\) up
to its binary root, yielding the path \(u=u_0,u_1,\ldots,u_j\). Since
\(u_i\) is an odd divisor of \(u_{i+1}+1\), the even quotient is at least
two, so \(u_{i+1}-1\ge2(u_i-1)\). In particular
\[
 \sum_{i=0}^j\frac1{u_i}<\frac2{u-1}\le2^{-106}.
\]
Here \(u\) is odd, hence \(u-1\ge2^{107}\). Delete this whole path and \(z,w\), counting overlaps only once. The
remaining support is closed, because whenever a deleted nonroot is supplied
by another vertex, that unique supplier is also deleted. The negative
child \(v\) remains and loses its supplier. It is different from 5 because
5 has the fixed supplier 19. The four inclusions survive, and the remaining
cost is at most five. Even though the path length varies, the ratio loss is
less than \(R(2^{-a}+1/z+1/w+2/(u-1))<19R\,2^{-110}<2^{-105}\).
The one-tip exclusion contradicts this support. Hence **every supplier of a
negative ordinary vertex is below \(2^{107}\)**. In particular, all
negative vertices except \(z,w\) are below \(2^{106}+1\), since every nonroot
has a supplier and \(2v\le u+1\) at every ordinary edge. A positive
vertex \(t\ge2^{107}\) has only positive ordinary children. Its successor is
two modulo three, so \(v_2(t+1)\) is odd.
