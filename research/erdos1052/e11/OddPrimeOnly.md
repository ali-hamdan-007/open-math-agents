# Large odd indices must be prime

Under paired-source H2, an odd square index $k=p^2$ has $p<2^{55}$. Thus
the only potentially unbounded indices are odd primes. For a prime
$k=p\ge2^{55}$, the Mersenne number $a=2^p-1$ is either prime or the
product of two distinct primes, both 2 modulo three. This is a mathematical
proof with exact rational finite-tree certificates, separate from the Lean
proof of the 113 exclusion.

## Two consequences of the clipped support bounds

Use the published normalized equation, closed support, ordinary source
separation and window notation of [EvenIndexBound.md](EvenIndexBound.md).
In this section $k$ is $p$ or $p^2$ with $p$ an odd prime at least $2^{55}$.
Every ordinary binary root $r$ exceeds $p$. Indeed the published
`index_factor_below_source` produces a prime dividing $k$ strictly smaller
than $r$, and $p$ is the only such index divisor. Removing at most four
specified source primes therefore leaves the same window of width $2^{-50}$.
The full successor ternary valuation is seven since the index is odd.

First, a clipped support of ternary cost **at most three** satisfying
the window, the four inclusions $5,11,19,31$ and the fixed bans is impossible.
The earlier certificate forces $23,37,43,61,127$ under this cost.
[verify_cost_three_empty.py](verify_cost_three_empty.py) closes the resulting
459-node tree with 230 strict rational upper bounds. The checker admits any
untested or suspected pseudoprime as a possible vertex; a prime is never
excluded by its strong Fermat compositeness screens. Thus any fourth negative
binary root would give an impossible support after deleting four negative
roots. The normalized odd source $(2^a+1)/3\equiv1\pmod3$ is ordinary
squarefree, so its negative primes occur in even number. H2 gives two.
**There are exactly two negative ordinary binary roots.**

Second, a clipped support of ternary cost **at most five** cannot have two
distinct negative vertices other than 5 with no supplier inside the clipped
support. [verify_two_unsupplied.py](verify_two_unsupplied.py) closes 122,961
nodes with 61,481 strict rational upper-bound leaves. Here “no supplier”
means no other vertex $r$ of the clipped support has the vertex dividing
$r+1$.

The soundness argument extends the earlier chain bound as follows. At each
search node with known vertices $K$, choose which of two required
unsupplied negative vertices belong to $K$. Test every subset of the
currently unsupplied negative vertices of $K$ other than 5, of sizes zero,
one and two, up to the number available. The remaining $j$ choices lie
outside $K$ and are at least the current minimum $L$ of all unseen vertices.
Delete them temporarily from the putative true support. This preserves
ordinary closure, because no vertex supplies them; it preserves $K$, and
it reduces available ternary cost by at least $j$. Restore their abundance
with the factor $(1+1/L)^j$. The chosen known vertices are ineligible as
ordinary factors of any successor in the chain bound. Maximize the resulting
rational upper bounds over these assignments before pruning the node. The
binary membership split itself uses the unconstrained list of possible
next vertices. The endpoint caps, unlisted-tail bounds, and completeness of
that split are given in [EvenIndexBound.md](EvenIndexBound.md).

In particular, there cannot be two distinct positive-modulo-three binary
roots $r_1,r_2\equiv19\pmod{24}$. Each would supply a negative prime from
$(r_i+1)/4$. These two negative children are ordinary and distinct by
uniqueness. Neither can be 5, since 19 already supplies 5 and 19 is not a
binary source at an odd index ($3\nmid a$, while the order of $-2$ modulo
19 is 9). Neither is a binary-source prime. Delete $r_1,r_2$ and the two
negative binary roots. The remaining support has cost at most five, keeps
$5,11,19,31$, and contains the two distinct children without a supplier.
This contradicts the second certificate.

## Refining the squarefree block argument

Use the disjoint cyclotomic blocks from [OddIndexContraction.md](OddIndexContraction.md).
For $d>1$ squarefree dividing $a$, $B_d=\Phi_{2d}(2)$ is 3 modulo eight.
If $B_d$ has no negative source factor, it contains a positive binary root
congruent to 19 modulo 24. Therefore **at most one squarefree block can
have no negative factor**. Distinct blocks are coprime, and the only
available negative binary roots are the two identified above.

Suppose $a$ has two distinct prime divisors $q,s$. Then $B_q,B_s,B_{qs}$
are three disjoint squarefree blocks of interest. Since they cannot contain
more than the two negative roots, exactly two of them must contain one
negative each, and the third contains none. A source factor with exactly
one negative prime is 2 modulo three, by simplicity. As $-2\equiv1\pmod3$,
$B_q\equiv q$, $B_s\equiv s$, and
$B_{qs}=\Phi_{qs}(-2)\equiv\Phi_{qs}(1)=1\pmod3$.
Here $\Phi_{qs}(1)=1$ follows, for example, by evaluating
$\Phi_q(x^s)/\Phi_q(x)$ at 1. Consequently the two negative-containing
blocks must be $B_q$ and $B_s$, with $q\equiv s\equiv2\pmod3$.
Neither prime can occur twice in $a$: if $q^2\mid a$, the additional
disjoint block $B_{q^2}=\Phi_{q^2}(-2)\equiv\Phi_{q^2}(1)=q\equiv2\pmod3$
would contain a third negative root. Therefore $a=qs$ with $q,s$ distinct
and both negative.

If $a$ has only one prime divisor it is prime. In fact $a=2^k-1\equiv7\pmod8$
at these indices. In a prime power $a=q^e$, this forces $e$ odd. An odd
$e>1$ would make $(q^e+1)/(q+1)$ an odd integer greater than one dividing
$2^k$. Thus $e=1$.

For $k=p^2$, the coprime factors $2^p-1$ and $(2^{p^2}-1)/(2^p-1)$
both exceed one: any common prime would divide $p$, which does not divide
$2^p-1$ by Fermat's theorem. Thus $a$ must have two prime divisors.
The first block $2^p-1$ would have to equal one of the two negative primes
in $a=qs$, yet $2^p-1\equiv1\pmod3$ for $p$ odd. This rules out $p^2$ at
the stated scale.

The earlier divisor-count result excludes all other odd composite shapes.
Together with the even-index bound, all composite $k$ satisfying H2 obey
$k<2^{110}$. This does not bound the surviving prime indices.
