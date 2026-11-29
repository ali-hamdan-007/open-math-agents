# Why the 37-prime window witness cannot lift

The 37-prime support passes the published product window, ordinary-successor closure, unique incoming factors, squarefreeness and ternary budget. It also passes the one-sided window of width $2^{-55}$. An exact dyadic count excludes it for every index.

Let $T$ be the support after erasing the two binary-source primes $z,w$, and write $A=\sum_{p\in T}v_2(p+1)$. The exact normalized identity gives

$$
2^k=a+1=13+A+v_2(z+1)+v_2(w+1).
$$

Here $8192=2^{13}$ and every other factor outside the successor products and $2^{a+1}$ is odd. Every ordinary prime dividing $2^a+1$ for odd $a$ is 1 or 3 modulo 8, by the published `source_mod_eight`. Consequently $v_2(z+1),v_2(w+1)\in\{1,2\}$. For the certified support, $A=264$. The three possible integers $279,280,281$ lie strictly between $2^8$ and $2^9$. No choices of $z,w$ or $m$ can complete this support to an H2 predecessor. Run `python3 verify_window_compatibility.py` to replay the arithmetic and the exact primality and support certificates.

## Reconstruction for a fixed support and prime index

Test whether any of $13+A+d$, for $d\in\{2,3,4\}$, is a power of two with admissible prime exponent $k>59$. For each surviving value, put $a=2^k-1$, $S=(2^a+1)/3$ and $c=\sum_{p\in T}v_3(p+1)$. Because $k$ is an odd prime, $a\equiv1\pmod 3$ and $3\nmid S$. Let $H$ be the product of the primes of $T$ which do not divide any successor $p+1$ inside $T$, and put $B=\gcd(S,H)$.

The normalized balance makes each ordinary source prime simple. Each factor of $S$ must be either one of $z,w$ or an unsupplied vertex of $T$. Thus $zw=S/B$. The unsupplied vertices not dividing $S$ must divide exactly one of $z+1,w+1$, each with multiplicity one. The ternary valuation of these two successors is $7-c$. It follows that

$$
L=zw=S/B,\qquad J=(z+1)(w+1)=2^d 3^{7-c} H/B.
$$

Reject $c>7$. Otherwise $z+w=J-L-1$; test for two distinct positive integral roots of $x^2-(J-L-1)x+L$. Verify primality, the lower bounds, the two ternary divisibilities, disjointness from $T$, and the original normalized identity. To claim an H2 witness, reconstruct $m$ with its stipulated binary, ternary and simple components, then verify every original hypothesis, including Fermat primality. This fixed-support test leaves unbounded supports open.
