# The Fermat index has at most seven divisors

Under the paired-source H2 assumptions, let $\tau(k)$ be the number of positive
divisors of $k$. Then

$$
\tau(k)\le 7.
$$

An odd index has shape $p^e$ with $1\le e\le6$, $pq$, or $p^2q$, for distinct odd primes where applicable. For even indices write $k=2h$ with $h$ odd, using the inherited restriction $4\nmid k$. Then $2\tau(h)=\tau(k)\le7$, so $\tau(h)\le3$. As $k>59$, the even index is **twice a prime or twice the square of a prime**. These conclusions are mathematical proofs.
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

The index can still be an arbitrarily large prime at the level of this divisor
bound. It does not supply the uniform upper bound required by H2.
