# An unbounded relaxation retaining the entire dyadic seed

For the live Erdős 1052 H3 branch, there are integers $n$ satisfying every
arithmetic antecedent other than $\sigma^*(n)=2n$ for which all of the
following additional conclusions hold simultaneously. Write $a=v_2(n)$,
$S$ for the repeated odd prime divisors, and $P$ for the simple odd prime
divisors.

- The full seed $2^a+1$ divides $n$.
- The exact identities $v_r(\sigma^*(n))=v_r(2n)$ hold at $r=2$ and
  at **every** $r\in S$.
- The distinguished prime is 257, with an odd seed valuation and an odd
  valuation from a separate simple prime.
- Both $a$ and $|S|$ tend to infinity. So does the reciprocal sum over
  repeated primes congruent to one modulo three. The simple dyadic cost
  $T=\sum_{q\in P}v_2(q+1)$ equals $a+1-|S|$ and tends to infinity.
- Unitary abundance $\sigma^*(n)/n$ exceeds two and tends to a constant
  between $2.000021202874$ and $2.000021202875$.

Thus seed factoring, these local equalities, the lower bounds on $a$,
$|S|$ and $T$, and the necessary abundance inequality do not yield a
finite upper bound on this relaxation.

## A finite set of simple primes

Let $Q$ be the primes $13\le q\le60793$ with $q\equiv1\bmod6$ and
$257\nmid q+1$. Let $D$ consist of all odd prime factors of all $q+1$
for $q\in Q$, after deleting the primes in $Q$. Trial division and
exact integer multiplication give

$$
|Q|=3035,\quad C=\sum_{q\in Q}v_2(q+1)=6074,\quad |D|=424,
\quad\max D=17989.
$$

Also $5\in D$, $3,257\notin D$, and the product
$V=\prod_{q\in Q}(1+1/q)$ lies in the interval above. In particular all
odd factors of the components $q+1$ for this abundance-producing set will
be present in $n$. Let $H=\operatorname{lcm}(514,\{q-1:q\in Q\})$ and,
for $k\ge1$, put $a=8(1+Hk)$. Then $a\equiv8\bmod16$. For every
$q\in Q$, Fermat's theorem gives $2^a+1\equiv257\bmod q$, so no member
of $Q$ divides the seed. Writing $u=a/8$ gives $u$ odd and $u\equiv1\bmod257$.
The binomial expansion of $(-1+257)^u+1$ modulo $257^2$ shows
$v_{257}(2^a+1)=1$.

Let $S$ be the union of $D$, all prime divisors of $2^a+1$, and the
first $\lfloor a/8\rfloor$ primes above 60793 congruent to 7 modulo 12.
These additional primes are one modulo three and three modulo four.
They cannot divide a square plus one, hence are outside the seed.
The sets $S$ and $Q$ are disjoint, and $3\notin S$. Dirichlet's theorem
for arithmetic progressions gives the extra primes. The divergence of
their reciprocal sum proves the assertion about repeated-prime reciprocal
mass. [Dirichlet's theorem and reciprocal sums, Lecture 18, §18.4](https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/mit18_785f21_lec18.pdf)

For a prime divisor $r$ of the seed, the order of 2 modulo $r$ divides
$2a$ and does not divide $a$. Its 2-adic valuation is therefore four,
so $r\equiv1\bmod16$. The supplement to quadratic reciprocity gives
$(2/r)=1$, hence the order divides $(r-1)/2$ and $32\mid r-1$. This
verifies the H3 seed-divisor congruence for all applicable $t$ (2 and 3).
Since every seed prime exceeds 32 and $2^a+1<2^{a+1}$, there are at
most $\lfloor a/5\rfloor$ distinct seed primes. With $s=|S|$ we have

$$
\lfloor a/8\rfloor\le s\le424+\lfloor a/5\rfloor+\lfloor a/8\rfloor .
$$

## Supplying every repeated prime

For $r\in S$ put
$b_r=v_r(2^a+1)+\sum_{q\in Q}v_r(q+1)$. Choose $L\ge a$ divisible
by 256 and all $p-1$ for $p\in S\cup Q$, with $L>1+\max_{r\in S}b_r$.
Every repeated exponent will equal $L$. A repeated component $p^L+1$
is one modulo $p$ and two modulo every other prime of $S$.

For each $r\in S$ choose a distinct simple prime $h_r>5^L+1$ satisfying

$$
h_r\equiv1\pmod {12},\qquad
h_r\equiv1\pmod s\quad(s\in S,\ s\ne r),\qquad
h_r\equiv r^{L-b_r}-1\pmod {r^{L-b_r+1}}.
$$

The moduli are pairwise coprime, and each prescribed residue is a unit.
The Chinese remainder theorem and Dirichlet's theorem give arbitrarily
large choices, so choose all of them outside the finite set $S\cup Q$.
Then $h_r+1$ contributes exactly $L-b_r$ units at $r$ and zero at all
other primes of $S$.

Set $N=a+1-2s-C$. The upper bound on $s$ makes $N$ nonnegative for all
sufficiently large $k$. Choose $N$ further distinct simple primes larger
than $5^L+1$, outside the already chosen primes, each congruent to one
modulo $12\prod_{r\in S}r$. Form $n$ with 2-exponent $a$, repeated prime
powers $r^L$ for $r\in S$, and all the designated simple primes.

## Balance and the remaining H3 clauses

At $r\in S$, the seed and $Q$ supply $b_r$, its designated prime supplies
$L-b_r$, and the other components supply zero. Thus $v_r(\sigma^*(n))=L$.
Also every prime power of the seed divides $n$. At 257 the contribution
of $Q$ is zero, and $b_{257}=1$. Its designated prime supplies $L-1$,
which is odd. Each repeated prime has a distinct supplier, and $h_5$ alone
supplies at least two units at 5.

At 2 each repeated component contributes one unit, since its exponent is
even. The designated and further simple primes each contribute one.
The exact dyadic balance is $s+s+C+N=a+1$. In particular $T=a+1-s$.
The number of prime divisors of $n$, including 2, is
$1+2s+3035+N=a+2+3035-6074$, which is odd. All simple primes are
one modulo three and at least 13, all repeated exponents are even, and
$3\nmid n$. The small member 5 of $S$ makes the H3 admissibility
conjunction false. Since $v_2(a)=3$, the seed-membership cases at larger
dyadic valuations have false premises, and the case requiring 257 holds.
All exponent-class restrictions at 257, 65537 and 641 have false
premises because $256\mid L$. This accounts for the structural H3
antecedents, including the requirements on 5, 7 and the separate odd source.

Finally the factors from $Q$ give $\sigma^*(n)/n>V>2$. The logarithm
of the contribution from all remaining factors is at most
$2^{-a}+(2s+N)5^{-L}\le2^{-a}+(a+1)5^{-a}$, using $\log(1+x)\le x$.
Thus the abundance tends to $V$. A missing odd valuation can also be
identified directly. The component $5^L+1$ is twice an odd integer
greater than one. No prime of $S\cup Q$ divides this component, and every
other simple prime exceeds it. Hence an odd prime dividing $5^L+1$
is absent from $n$, although it divides $\sigma^*(n)$.

The command `python sieve/verify-h3-upper-route-obstruction.py` checks the finite core,
its exact abundance interval, and the modular and counting arithmetic.
The existence of the supplier and additional primes uses the theorem on
primes in reduced arithmetic progressions. An independent audit reproduced
the finite certificate and checked every live-H3 auxiliary clause. It also
found a second explicit global defect: 13 receives contributions from both
the simple components at 103 and 181, beyond the single exponent assigned to
13. The construction therefore isolates the missing simple-prime balances;
it is not a counterexample to unitary perfection or to the H3 target.

