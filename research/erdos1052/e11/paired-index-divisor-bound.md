# The Fermat index has at most six divisors

Under the paired-source H2 assumptions, let $\tau(k)$ be the number of positive
divisors of $k$. Then

$$
\tau(k)\le 6.
$$

An odd index has shape $p^e$ with $1\le e\le5$, $pq$, or $p^2q$, for distinct odd primes where applicable. For even indices write $k=2h$ with $h$ odd, using the inherited restriction $4\nmid k$. Then $2\tau(h)=\tau(k)\le7$, so $\tau(h)\le3$. As $k>59$, the even index is **twice a prime or twice the square of a prime**. These conclusions are mathematical proofs.
The finite index exclusion in IndexExclusions.lean is a separate Lean result.

## A distinct payment for each ordinary prime dividing the exponent

Put $a=2^k-1$ and use the upstream normalized support $Q$. Its ordinary primes
are simple. Every ordinary prime factor of the binary source $2^a+1$ belongs
to $Q$, and the ordinary prime factors of every $r+1$, $r\in Q$, belong to
$Q$. A prime of $Q$ is supplied at most once by all the sources combined.
In particular a binary-source prime cannot also divide $r+1$ for $r\in Q$,
and two distinct $r\in Q$ cannot supply the same ordinary prime. These are
the conclusions called `facts` in the published reduction. Its
`two_negative_large` puts 19 in this same $Q$. As $3^8=6561$ and the binary
source supplies at least one factor of three, the normalized balance gives
$\sum_{s\in Q}v_3(s+1)\le7$.

For each prime $q\ge5$ dividing $a$, define $A_q=(2^q+1)/3$. The quotient
$a/q$ is odd, so $A_q$ divides the binary source. Since $q$ is prime to 6,
$2^q+1$ is either 3 or 6 modulo 9, so $3\nmid A_q$. Also $3A_q\equiv1\pmod8$,
hence $A_q\equiv3\pmod8$. If an odd prime $r$ divides $A_q$,
$2^q\equiv-1\pmod r$ implies that the order of 2 modulo $r$ is $2q$:
the only other possible order is 2, which would give $r=3$.
Consequently the sets of prime factors of $A_q$ for different $q$ are
pairwise disjoint.

If $A_q$ contains a prime $s\equiv2\pmod3$, choose it. Otherwise all of its
prime factors are one modulo three. Every prime $r$ dividing $A_q$ is one
or three modulo eight, by the upstream theorem `source_mod_eight` (for an
odd exponent, minus two is a square modulo $r$). Because $A_q\equiv3\pmod8$,
at least one such $r$ is three modulo eight. This $r$ is 19 modulo 24.
The odd number $(r+1)/4$ is two modulo three, so it contains a prime
$s\equiv2\pmod3$. Choose this $s$. In both cases $s\in Q$ and
$v_3(s+1)\ge1$.

The selected primes $s$ are distinct as $q$ varies. Two direct selections
cannot coincide by the order calculation. A direct and an indirect one
cannot coincide by binary-source and successor separation. For two indirect
ones, the primes $r$ supplying them belong to disjoint sets of binary-source
prime factors, so uniqueness of the supplying prime precludes a coincidence.

No selected $s$ can be 5. A direct one would have order $2q$ modulo 5, which
is impossible. An indirect one would require its supplier $r$ to equal 19
because $19\in Q$ already supplies 5. The order of 2 modulo 19 is 18
($2^9\equiv-1$ and $2^3\not\equiv-1$ modulo 19). If $19\mid A_q$ then
$2q=18$, which is impossible for prime $q$. Finally, 5 itself belongs to
$Q$ and $v_3(5+1)=1$. This leaves at most six payments for the
distinct primes $q\ge5$ dividing $a$.

## From prime factors of the exponent to divisors of the index

For each divisor $d>2$ of $k$, Bang's primitive divisor theorem for $2^d-1$
gives a prime $q$ whose multiplicative order for 2 is exactly $d$. Its only
exception at $d>2$ is $d=6$, excluded by the inherited condition $6\nmid k$.
This prime divides $2^k-1=a$, and $q\ne3$ since the order modulo 3 is 2.
Different $d$ give different $q$, so there are at most six divisors $d>2$.
For odd $k$ adding the divisor 1 yields $\tau(k)\le7$. For even $k$, $3\mid a$ because $2^k\equiv1\pmod3$. The quotient $a/3$ is odd, so $2^3+1=9$ divides $2^a+1$. The binary source then consumes two of the eight ternary units; at most six remain for $Q$. Reserving one for 5 leaves at most five distinct primes $q\ge5$ dividing $a$. Adding the divisors 1 and 2 gives $\tau(k)\le5+2=7$ also in this case.
[Bart Michels, Zsigmondy's Theorem, theorem and elementary proof](https://pommetatin.be/files/zsigmondy_en.pdf)

## Excluding the equality case at seven divisors

For an even index, $4\nmid k$ implies $k=2h$ with $h$ odd. Then
$\tau(k)=2\tau(h)$ is even, so the preceding upper bound gives $\tau(k)\le6$.

If an odd index had seven divisors, it would be $k=p^6$ for an odd prime
$p$. The following six integers multiply to $a$:

$$
B_i=\frac{2^{p^i}-1}{2^{p^{i-1}}-1},\qquad 1\le i\le6.
$$

They are greater than one and pairwise coprime. Indeed, if $i<j$, the
geometric-sum expression gives $B_j\equiv p\pmod{B_i}$. Fermat's theorem
gives $2^{p^6}\equiv2\pmod p$ since $p^6\equiv1\pmod{p-1}$, hence $p\nmid a$.
All the $B_i$ are one modulo three since each is a sum of an odd number of
alternating powers of $-1$. Also $3\nmid a$ as $k$ is odd. At most six
ordinary primes divide $a$, so each $B_i$ is a power $q_i^{e_i}$ of a
different prime $q_i\ge5$. Each $q_i$ has already been assigned one of the
six available paying primes besides 5.

Suppose $q=q_i\equiv2\pmod3$. Then $B_i\equiv1\pmod3$ forces $e_i$ to be
even. The integer
$$
C=\frac{2^{q^2}+1}{2^q+1}
$$
divides the binary source since $q^2\mid a$ with odd quotient. Its
alternating-sum expression at $2^q\equiv-1\pmod3$ gives
$C\equiv q\equiv2\pmod3$. Choose a negative prime $s\mid C$. It has order
$2q^2$ for 2. In fact the only other possibilities are 2 and $2q$,
both of which imply $2^q\equiv-1\pmod s$. The same alternating sum then gives
$s\mid q$, whereas $2^q+1\equiv3\pmod q$ and $q\ge5$.
This $s$ cannot be 5 and cannot coincide with a direct paying prime from
any of the $A_{q_j}$, whose order is $2q_j$. It cannot coincide with an
indirect one by source separation. This would be a seventh available
payment besides 5. Thus every $q_i$ is one modulo three.

Now $A_{q_i}\equiv1\pmod3$, because $q_i\equiv1\pmod6$ gives
$2^{q_i}\equiv2\pmod9$. Any negative prime factor of $A_{q_i}$ would have
to occur along with a second distinct negative prime factor, since every
ordinary binary-source prime is simple. Both factors would pay. The second
one is distinct from the assignments for the other five $q_j$ by the same
source separation and disjointness. This again exceeds the six available
payments. Hence all six $A_{q_i}$ use indirect payments. A given large
negative binary-source prime is different from each of these by source
separation and is also different from 5. This final contradiction excludes
$k=p^6$ and proves the claimed uniform divisor-count bound.

The index can still be an arbitrarily large prime at the level of this divisor
bound. It does not supply the uniform upper bound required by H2.
