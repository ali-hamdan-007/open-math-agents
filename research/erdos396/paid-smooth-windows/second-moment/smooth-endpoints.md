# A larger paid-prime cutoff on sieved smooth windows

Take the smooth-window construction with fixed width $h$, endpoints $n=M_0(Qt)^D-1$ for $t\in[T,2T)$, $W=\log T$, $H=h\tau(D)$, and the parameter sieve through
\[
z=\exp\!\left(\frac{W}{800H\log W}\right).
\]
All notation and choices through the parameter sieve are as in the [original construction](../wave3/sieved-smooth-windows.md). Choose $t$ uniformly from the survivors of that sieve. There is an absolute $\kappa>0$ such that, with probability $1-o(1)$, every prime at most
\[
Y=\exp\!\left(\frac{\kappa W}{\log(H\log W)}\right)
\]
is paid for the entire window. The limit fixes $h$ and lets $T$ tend to infinity. The ratio $\log Y/\log z=800\kappa H\log W/\log(H\log W)$ diverges. The original largest-prime-factor bound applies to every such endpoint.

## Conditioning the sieve on a prime-power class

Let $\rho(p)$ denote the number of excluded parameter residues modulo $p$ in the original sieve, and put $S=\sum_{U<p\le z}\rho(p)/p$ and $V=\prod_{U<p\le z}(1-\rho(p)/p)$. The original argument gives $S\le 8H\log W=W^{o(1)}$ and $V\ge e^{-2S}$. Its odd-order inclusion–exclusion truncation at $J$ bounds the survivor count below by $(3/4)TV$ minus $\exp((0.16+o(1))W)$. The latter error is $o(TV)$.

Now take a prime $p>z$ and a set $\mathcal A$ of residues modulo $p^r\le T^{1/4}$. For each subset of sieving primes, the CRT multiplies the main term by $|\mathcal A|/p^r$. It multiplies the bound on integer counting errors by at most $|\mathcal A|$, since we run the same count for each residue separately. The even-order truncation at $J+1$ gives an upper bound for the count of surviving parameters in $\mathcal A$. Its main term is at most $(5/4)TV|\mathcal A|/p^r$, using the same bound on the discarded tail as at order $J$. Its accumulated error is at most
\[
|\mathcal A|\exp((0.16+o(1))W)
=o\!\left(TV|\mathcal A|/p^r\right).
\]
For the empty set the count is zero. Dividing by the lower bound on the survivor count gives conditional probability $O(|\mathcal A|/p^r)$, uniformly in $p,r$ and $\mathcal A$ with the stated restrictions.

## Payment at the newly covered primes

Write $F(t)=M_0(Qt)^D$. Fix $z<p\le Y$ and $1\le j\le h$. The polynomial congruence $F(t)\equiv j\pmod p$ has at most $g_p=\gcd(D,p-1)$ roots. Each root is a unit and $F'(t)$ is nonzero modulo $p$ because $p>U>D$, and the coefficients are units modulo $p$. For a fixed such root, the lift map $t\bmod p^r\mapsto F(t)-1\bmod p^r$ bijects its $p^{r-1}$ lifts with the residues extending $n\equiv j-1\pmod p$. Inductively, at each one-digit extension of $t$ the next digit of $F(t)-1$ runs through all possibilities, by the linear Taylor expansion and invertibility of $F'(t)$.

Take $r=\lfloor W/(4\log p)\rfloor$, which tends to infinity uniformly over $z<p\le Y$. Because $p>2h$ eventually, a root belongs to only one window offset, and the demand at $p$ is $k=v_p(F(t)-j)$. If $1\le k\le r/12$, failure forces fewer than $r/12$ carries among the first $r$ levels. Among the $r-1$ upper digits, each digit at least $\lceil p/2\rceil$ independently forces a carry, so the fraction of lifts in this case is bounded by $O(e^{-cr})$ by a binomial lower-tail estimate with absolute $c>0$. If $k>r/12$, the fraction of lifts satisfying $p^{\lfloor r/12\rfloor+1}\mid F(t)-j$ is $p^{-\lfloor r/12\rfloor}=O(e^{-cr})$ after reducing $c$. Both necessary conditions use only residues modulo $p^r$. Summing over the roots for all offsets, the density of the resulting union of classes is at most $O(hg_pe^{-cr}/p)$. The conditional sieve estimate gives the same upper bound for the probability of failure at $p$.

As in the original prime-reciprocal estimate, the identity $g_p=\sum_{\ell\mid D,\ \ell\mid p-1}\varphi(\ell)$ and Brun–Titchmarsh for $p\ge U$ yield
\[
\sum_{U<p\le Y}\frac{hg_p}{p}\ll H(1+\log\log Y)\ll H\log W.
\]
For $z<p\le Y$ we have $r\ge\log(H\log W)/(4\kappa)-1$. Choosing a positive absolute $\kappa<c/8$ therefore gives
\[
\mathbb E\#\{z<p\le Y:p\text{ unpaid}\}
\ll (H\log W)^{1-c/(4\kappa)}=o(1).
\]
Primes through $z$ are already paid on the survivors. This proves simultaneous payment through $Y$.

The fixed-progression macroscopic bands contain no factors of these windows eventually, since $P^+(W_h(n))=n^{o(1)}$ holds throughout the family. To pay an entire offset, any further probabilistic estimate must reach prime factors in the residual interval between $Y$ and the cyclotomic ceiling. The conditional CRT argument above needs enough parameter samples to resolve lifts modulo $p^r$, even before accounting for the base sieve. In particular the parameter interval has length $T$ and cannot guarantee uniformity of general residue classes modulo $p$ when $p>T$. The cyclotomic ceiling is much larger than $T$: its logarithm is asymptotic to $\lambda D W$ with $\lambda D\to\infty$. On the event of simultaneous payment through $Y$, every remaining unpaid prime dividing a given offset exceeds $Y$, so the product bound gives at most $\lfloor\log(n-i)/\log Y
floor$ failures at that offset. This upper bound grows with $T$ and yields no positive lower bound on the probability of full payment at even one offset.
