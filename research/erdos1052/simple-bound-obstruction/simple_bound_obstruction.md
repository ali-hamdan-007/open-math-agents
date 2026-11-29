# The simple-prime bound for Erdős 1052

Target `Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R1.H3` remains open in this work. The following are a Lean-checked consequence of its equality, an unconditional finite arithmetic certificate, and a conditional characterization of a weakened problem.

## What the equality forces

Let $C=\prod_{v\mid c,\ v\text{ prime}}(1+v^{\nu_v(c)})$, $u=(2^a+1)C$, $n=2^ac\prod_{p\in S}p$, and $V=u\prod_{p\in S}(1+p)$. For every odd prime $r$, the equality $V=2n$ gives

$$\nu_r(u)+\sum_{p\in S}\nu_r(1+p)=\nu_r(c)+{\bf1}_{r\in S}.$$

Consequently a finite odd-prime set $T$ can discard at most $\sum_{r\in T}(\nu_r(c)+1)$ candidates. This bound is independent of $a$ and $S$. In particular, H3 with arbitrary finite $T$ is equivalent to H3 with $T=\varnothing$, after increasing $B$ by this explicit constant. `FiniteAvoidance.lean` proves the identity, the single-prime capacity, and the finite-set bound for any additional predicate on $p$. The unused core assumptions in those lemmas are unnecessary for this inference.

For $r\in S$, the right side is exactly one. Such an $r$ either divides $u$ or receives precisely one copy from one $1+p$ with $p\in S$. In the latter case $p>r$, since $1+p$ is even. Thus the three tests on the middle prime $p$ (avoid the seed, avoid $C$, and have a larger supplier) reduce to the existence of a larger supplier. A marked $p$ forms the middle term of a path $q\mid1+p$, $p\mid 1+t$, in which $q=2^k-1>3$ is prime. Distinct marked $p$ require distinct $q$ by the exact simple valuation. The fourth lemma in `FiniteAvoidance.lean`, `marked_by_simple_le`, checks the resulting cardinal bound for any finite set of simple odd witnesses. A counterexample to H3 would therefore establish infinitude of Mersenne primes. Assuming finitely many such primes, H3 holds with $B=0$ by including all of them in $T$.

## Unconditional finite certificate

Take $c=625$, $a=738$, and $T$ all odd primes through $29$. Start with $S_0=\{3,7,11,13,19,37,79,109,157,313\}$ and add $131071$. Add the following two paths.

| Mersenne $q$ | Marked $p$ | Supplier $t$ |
|---:|---:|---:|
| $2^{31}-1$ | $1769526525127$ | $56624848804063$ |
| $2^{61}-1$ | $6382573449503504856367$ | $3267877606145794486459903$ |

The last two elements of $S$ are $Q=2^{521}-1$ and

$$x=32399156622611270241964883782325400511696118237506381865968902078463.$$

Here $|S|=19$. The size bound $S\subseteq[3,u]$, all primality and coprimality tests, and all marked-prime predicates hold. The two displayed $p$ are exactly the marked primes. At every prime of $n$, the valuations of $V$ and $2n$ agree except at $x$ and $Q$, where they are zero and one, respectively. All valuations through $29$ agree. The first prime outside the support with a discrepancy is $31$. Direct rational arithmetic gives $2<V/n<2.00001$. Thus the full product equality fails.

`verify_example.py` checks these claims using only integer arithmetic and Python's standard library. The prime certificates use the complete known factorization of $s+1$ for each large candidate $s$. For each prime power $l^e\parallel s+1$, the verifier exhibits a norm-one element $z$ in $(\mathbb Z/s\mathbb Z)[i]$ with $z^{s+1}=1$ and $z^{(s+1)/l}\ne1$ modulo **every** prime divisor of $s$, verified by a gcd of its two coordinates. For every prime $h\mid s$, the norm-one group over $\mathbb F_h[i]$ has order $h-1$ in the split case and $h+1$ in the nonsplit case. Its order is divisible by every $l^e$, and therefore $s+1\le h+1$. This certifies $h=s$. The smaller factors are verified recursively or by trial division.

## Conditional obstruction with arbitrarily many marked primes

Assume there are infinitely many Mersenne primes. Fix a desired number $m\ge1$ of marked middle primes, a finite set $T$ of odd primes, and a finite cutoff $H$ (enlarge it to contain $T$). There is an example with the same $c=625$ satisfying every antecedent of H3 except $V=2n$ that has all the following properties simultaneously.

- At least $m$ middle primes meet the exact marked-prime predicate, including avoidance of $T$.
- Every prime valuation through $H$ is exact, including exterior primes.
- Every valuation at a prime of $n$ is exact except at two simple primes $x,Q>H$. Each is deficient by one.
- The exact dyadic budget and $2<V/n<2.00001$ both hold.

**Fixed core.** With $a_0=18$, the start set $S_0$ above satisfies the exact product identity. The equality can be verified directly using $2^{18}+1=5\cdot13\cdot37\cdot109$ and $625+1=2\cdot313$. Write $w=2^{17}-1=131071$ and include $w$ as an auxiliary simple prime. Let $R$ contain all odd primes up to $H$, all of $S_0$, and $5$. For $r\in R$ put $j_r=\nu_r(2^{18}+1)$. Choose $L$ divisible by every $\varphi(r^{j_r+1})$. For $a\equiv18\pmod L$ the seed valuations at every $r\in R$ will be exactly $j_r$. By infinite pigeonhole there is a residue class $b\pmod L$ containing infinitely many exponents of Mersenne primes.

**Paths.** Choose $m$ distinct, arbitrarily large Mersenne primes $q_i$ above $H$, $w$, and $\max S_0$. Choose all $p_i$ first, and then all $t_i$, each successively larger than all prior vertices. At the targeted $q_i$ impose $p_i\equiv q_i-1\pmod{q_i^2}$. At the targeted $p_i$ impose $t_i\equiv p_i-1\pmod{p_i^2}$. Make each new prime $7\pmod8$, and $1$ modulo every prime of $R\cup\{w,q_1,\ldots,q_m\}$ and every earlier new prime, with only its own target omitted. These are compatible reduced classes, so the Chinese remainder theorem and Dirichlet's theorem give the required primes. In particular no $r\in T$ divides $1+p_i$. The only odd prime of the designated support dividing $p_i+1$ is $q_i$, to multiplicity one. The analogous fact holds for $t_i+1$ and $p_i$. Later support primes exceed the earlier component. Odd prime divisors outside the support may occur.

**Top and padding.** Let $A$ be the sum of $\nu_2(1+s)$ for the vertices chosen so far, including $S_0$ and $w$. Pick $d\ge3$ with $A+d+b\equiv18\pmod L$. Choose a new prime $x$ larger than all previous vertices, with $x\equiv 2^d-1\pmod{2^{d+1}}$. For $r\in\{w,t_1,\ldots,t_m\}$ prescribe $x\equiv r-1\pmod{r^2}$. At all other designated odd primes (including those through $H$) prescribe $x\equiv1\pmod r$. Dirichlet's theorem again applies. Choose a Mersenne prime $Q=2^K-1>x+1$ with $K\equiv b\pmod L$. Let $a=A+d+K$. Then $a\equiv18\pmod L$, $a\ge K$, and $Q$ is the largest element of $S$. Thus $S\subseteq[3,(2^a+1)626]$. Since $\nu_2(626)=1$, the definition of $a$ gives the required dyadic equality.

**Verification.** Every new prime is $7\pmod8$, including $w$ and the Mersenne leaves. For an odd prime $h\equiv7\pmod8$, $2$ is a quadratic residue and $(h-1)/2$ is odd, so the order of $2$ is odd. Thus no new prime divides any $2^a+1$. None divides $626$. The fixed core and all exterior valuations through $H$ retain their precise values at $a_0$, except the newly included $w$ (when $w\le H$), whose required single copy comes from $x+1$. All $q_i,p_i,t_i$ receive exactly one copy, from $p_i,t_i,x$ respectively. Every older prime through $H$ other than $w$ gets no new odd supply. The two primes $x,Q$ are each missing their single incoming copy, since they exceed all earlier vertices and $Q+1$ is a power of two. This also verifies that every $p_i$ has a larger supplier, avoids both parts of $u$, and is marked.

**Numerical interval.** Without the varying paths, $x,Q$, and the seed factor $1+2^{-a}$, the abundance contribution is the fixed rational

$$R_* = \frac{2\cdot2^{18}}{2^{18}+1}\frac{2^{17}}{2^{17}-1}=\frac{68719476736}{34359607295}\in(2,2.00001).$$

All omitted factors exceed one. For each fixed $m$ their number is fixed, and all can be made arbitrarily close to one by choosing every $q_i$, then the remaining primes, and finally $K$ sufficiently large. Thus the strict upper bound holds as well.

This proves an equivalence for the relaxed question. Unbounded marked counts with those relaxed conditions imply infinitely many Mersenne primes, since all simple valuations are at most one. Infinitely many Mersenne primes in turn yield such examples for arbitrarily large $m$ and $H$. Closing the two top deficits and controlling the exterior factors above $H$ are genuine remaining conditions of H3. The conditional construction establishes no counterexample to the target.

## Reproduction

From the existing `fc1052` checkout run `../lean1052-runtime/bin/lake env ../lean1052-runtime/bin/lean ../e1052_simple_bound/FiniteAvoidance.lean`. From the present directory run `python verify_example.py`. The associated output logs are `lean_check.txt` and `example_check.txt`.
