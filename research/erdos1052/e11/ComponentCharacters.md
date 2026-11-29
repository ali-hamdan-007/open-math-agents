# The component identity and quadratic characters at a Fermat-prime lift

In the normalized support $Q$, draw the directed edge $p\to q$ whenever
an ordinary prime $q$ divides $p+1$. Every child is smaller than its parent
and has at most one parent. Each ordinary prime must be supplied once,
either from the binary source or from a single successor. Thus the graph
is a rooted forest; its roots are exactly the ordinary binary-source primes.
Vertices may have multiple children. The identity below uses all those
children, not an arbitrary choice of a path.

Let $C$ be a component with root $r$, and write $A_C=\sum_{p\in C}v_2(p+1)$,
$c_C=\sum_{p\in C}v_3(p+1)$ and $P(C)=\prod_{p\in C}(p+1)/p$. All
ordinary factors other than $r$ cancel exactly once, giving
$$
r P(C)=2^{A_C}3^{c_C}.
$$

Assume the additional H2 premise that $F=2^{2^k}+1$ is prime.
Because $a+1=2^k$, every source root divides $(F+1)/2$, and $F$ is one
modulo eight and five modulo twelve. Quadratic reciprocity therefore gives
$$
\left(\frac{r}{F}\right)=\left(\frac{-1}{r}\right),
\qquad
\left(\frac{2^{A_C}3^{c_C}}{F}\right)=(-1)^{c_C}.
$$
The known source congruence is $r\equiv1$ or $3\pmod8$. The multiplicative
group modulo $F$ has power-of-two order $F-1$. Consequently, every
3-modulo-eight ordinary root is a primitive root modulo $F$, and every
integer $rP(C)$ for a component with odd $c_C$ is a primitive root modulo
$F$. In the complementary parity cases the order divides $(F-1)/2$.
For odd $k$, the product of the ordinary binary roots is
$(2^a+1)/3\equiv3\pmod8$, so there is at least one such primitive
ordinary root. In particular a direct computation finding
$r^{(F-1)/2}\not\equiv-1\pmod F$ for a 3-modulo-eight ordinary root
would certify that the proposed Fermat lift is composite.

The two displayed signs themselves hold as Jacobi-symbol identities for a
composite Fermat number as well, by the same reciprocity calculation.
Fermat primality provides the maximal-order conclusion. The signs depend only
on $r\bmod8$ and $c_C\bmod2$ and cannot, by themselves, bound $k$ or force
a new negative payer. Relating the primitive-root order to a new numerical
upper bound on a component remains an additional obligation.

For prime index $k=p$, Fermat's little theorem gives $2^p\equiv2\pmod p$,
hence $F_p\equiv5\pmod{2^p-1}$. In particular, for every prime $q\mid a$,
$(q/F_p)=(5/q)=(q/5)$. The vertex $q$ here is a divisor of the exponent,
not necessarily a vertex of the unitary support graph.
