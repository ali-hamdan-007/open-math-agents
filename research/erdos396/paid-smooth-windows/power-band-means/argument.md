# Mean number of unpaid primes in a fixed progression

Fix a width $h\ge1$, an offset $0\le i<h$, a modulus $Q\ge1$ and a residue $b$. Put $W_h(n)=\prod_{j=0}^{h-1}(n-j)$. Let $n$ be uniform among integers in $[X/2,X)$ with $n\equiv b\pmod Q$. A prime $p$ is unpaid if $v_p(W_h(n))>v_p\binom{2n}{n}$. For each fixed integer $m\ge1$ define $N_m(n;X)$ as the number of unpaid primes dividing $n-i$ in $(X^{1/(m+1)},X^{1/m}]$. Then
$$
\lim_{X\to\infty}\mathbb E N_m(n;X)
=2^{1-m}\log(1+1/m).
$$
The sum of these limits equals the limiting mean number of all unpaid primes dividing $n-i$. The same limit holds if only primes above any fixed cutoff are counted. It also holds for an $X$-dependent lower cutoff $Y(X)$ with $\log Y(X)/\log X\to0$, by the tail bound below.

## Local conditions

There are $T=X/(2Q)+O(1)$ sampled endpoints. For $p\nmid Q$, each residue class modulo $p^r$ occurs $T/p^r+O(1)$ times, with error at most one. Legendre's factorial formula writes the supply as the sum over $s\ge1$ of the indicators of $2(n\bmod p^s)\ge p^s$. Equivalently these indicators are the outgoing carries in base $p$ doubling, the central-binomial case of Kummer's theorem.

For $p>\max(2(h-1),2,Q)$, $p\mid n-i$ implies that no other offset contributes to the demand; the least base-$p$ digit is $i$ and produces no carry. Whenever $p^2\nmid n-i$, failure is exactly the event of zero carries. A length-$r$ base-$p$ string has least digit $i$ and zero outgoing carries throughout exactly when every one of its remaining digits is in $[0,(p-1)/2]$. Its union of residues modulo $p^r$ thus has density
$$
\frac1p\left(\frac{p+1}{2p}\right)^{r-1}.
$$

## Fixed bands

Choose $\delta>0$ less than half the band's exponent width. On the interior band $X^{1/(m+1)+\delta}<p\le X^{1/m-\delta}$, we have $2X<p^{m+1}$ and $p^m/X\le X^{-m\delta}$ for sufficiently large $X$. There are no doubling carries above level $m$. The progression residue count with $r=m$ therefore gives the probability of divisibility and zero carries as
$$
\frac1p\left(\frac{p+1}{2p}\right)^{m-1}\left(1+O_Q(X^{-m\delta})\right).
$$
Any unpaid outcome omitted this way implies $p^2\mid n-i$. For any $Z>\max(2(h-1),2,Q)$, the sum of these square-event probabilities over $p>Z$ is bounded by
$$
\sum_{p>Z}p^{-2}+O_Q(\sqrt X/X)=O_Q(Z^{-1}+X^{-1/2}),
$$
since only primes at most $\sqrt X$ can occur. This tends to zero for $Z$ chosen to be the interior-band lower edge. The remaining main term tends by Mertens's reciprocal-prime theorem to
$$
2^{1-m}\log\frac{1/m-\delta}{1/(m+1)+\delta}.
$$
At the two discarded edges, the probability for each $p$ is bounded by the probability of divisibility, $1/p+O_Q(1/X)$. Summing the floor error costs $O_Q(\pi(X)/X)=o(1)$ by the prime number theorem. Mertens bounds the limsup contribution of the two edges by
$$
\log\frac{1/(m+1)+\delta}{1/(m+1)}
+\log\frac{1/m}{1/m-\delta}.
$$
As $\delta\downarrow0$ this tends to zero. This argument also treats $m=1$ and the top carries of primes near the lower band edges without special conventions.

## Uniform tail

Fix $Z>\max(2(h-1),2,Q)$ and consider $Z<p\le X^{1/(M+1)}$. Apart from the square events above, failure implies zero carries among the first $r=\lfloor\log X/\log p\rfloor$ digits. Because $p^r\le X$, each residue occurs at most $T/p^r+1\ll_Q T/p^r$ times. Thus the probability is at most
$$
C_Q p^{-1}(2/3)^{r-1}.
$$
In the range $r=k$, equivalently $X^{1/(k+1)}<p\le X^{1/k}$, the reciprocal-prime mass is bounded by an absolute constant independent of $X,k$. Indeed, Mertens gives a bounded error term for all arguments at least $2$ in $\sum_{p\le x}1/p-\log\log x$. When $X^{1/(k+1)}\ge2$, the difference of the two logarithmic terms is $\log(1+1/k)\le\log 2$. When the lower edge is below $2$, the upper edge is at most $2^{(k+1)/k}\le4$. As $k\ge M+1$, summing gives $O_Q((2/3)^M)$ for the no-carry contribution.

Each prime $p\le Z$ has vanishing unpaid probability. For a fixed offset $j$ and integer $J$, the probability of $p^J\mid n-j$ is at most $p^{v_p(Q)-J}+O_Q(1/X)$ for $J>v_p(Q)$, by the elementary linear congruence in the progression parameter. Outside the union of these prime-power events over all window offsets, the demand is at most $h(J-1)$. Let $a=v_p(Q)$ and $s=\lfloor\tfrac12\log X/\log p\rfloor$. For $s>a$, the digits in positions $a$ through $s-1$ are asymptotically uniform and independent under sampling from the progression: each extension of the forced lower $a$ digits occurs $T/p^{s-a}+O(1)$ times, so the error for any union of extensions is $O(p^{s-a}/T)=o(1)$. Each such digit at least $\lceil p/2\rceil$ forces an outgoing carry, whatever the incoming carry. The number of these digits under the uniform distribution tends to infinity in probability by the binomial law. Consequently the unpaid probability has limsup at most $h p^{a-J}$ for any $J>a$, and this tends to zero.

First letting $X\to\infty$, then $Z\to\infty$, gives
$$
\limsup_{X\to\infty}\mathbb E\#\{p\le X^{1/(M+1)}:p\mid n-i,\ p\text{ unpaid}\}
\ll_Q (2/3)^M .
$$
The fixed-band limits may therefore be summed. Numerically their sum is about $1.0156678457$ (use the accompanying independent calculation for the value).

This calculation also gives a window-wide mean $h$ times the same constant: for $p>h$ an unpaid prime divides exactly one window term, and the finitely many remaining primes contribute $o(1)$. The argument establishes first moments on a fixed progression. It gives no estimate for the probability of simultaneously paying every prime, for an $X$-dependent progression modulus, or for the polynomially parametrized smooth windows.

## References

- Franz Mertens, “Ein Beitrag zur analytischen Zahlentheorie,” *Journal für die reine und angewandte Mathematik* **78** (1874), 46–62. The reciprocal-prime estimate used here is $\sum_{p\le x}1/p=\log\log x+B_1+o(1)$.
- Carl Pomerance, [“Divisors of the middle binomial coefficient,” Theorem 3](https://math.dartmouth.edu/~carlp/amm2015.pdf), for the earlier individual-offset square-root obstruction. The band and tail deductions use only the elementary valuation formula and the prime estimates above.

The fixed-offset calculation specializes known carry statistics, including Ford and Konyagin’s stronger joint model in the unshifted case. See [Ford and Konyagin](https://ford126.web.illinois.edu/wwwpapers/binomial.pdf) and [Pomerance](https://math.dartmouth.edu/~carlp/amm2015.pdf). The uniform extension to prescribed subpower moduli is in [growing-moduli.md](growing-moduli.md).
