# Second-moment bounds on a fixed progression

Fix the width, progression, and offsets, and use the endpoint distribution and unpaid-prime terminology of the power-band argument. Write $t_p=\log p/\log X$ and let $N_i$ count all unpaid primes dividing $n-i$.

## One-offset variance

The product of the distinct primes counted by $N_i$ divides $n-i<X$, so their $t_p$'s sum to at most $1$. Cauchy–Schwarz gives
$$
N_i^2\le S_i:=\sum_{p\text{ counted by }N_i}1/t_p.
$$
On the interior of band $m$, the calculation of the counting measure with any fixed continuous exponent weight $f(t)$ gives the limiting integral $2^{1-m}\int f(t)\,dt/t$, by Mertens and partial summation. The original edge bounds apply to every bounded weight on a fixed band. For $f(t)=1/t$ the integral over the band equals $2^{1-m}$.

To sum these weighted limits, for $p>\max(2h,Q,2)$ put $r=\lfloor 1/t_p\rfloor$. Conditional on the uniform residue law modulo $p^r$, the bottom digit must equal $i$, with probability $1/p$. If $p\mid n-i$ has valuation $k\le r/12$, the demand equals $k$, and the unpaid event implies fewer than $r/12$ carries. The $r-1$ upper digits are independent and each forces a carry with probability at least $1/3$. A binomial lower-tail bound gives $O(p^{-1}e^{-cr})$ for this case. If $k>r/12$ and $r\ge24$, impose divisibility by $p^{\lfloor r/12\rfloor+1}$, which costs at most $p^{-1}e^{-cr}$ on reducing $c>0$. In either case the AP law for any union of residues modulo $p^r$ multiplies the bound by at most a fixed constant depending on $Q$, since $p^r\le X$. Small $r$ are covered by increasing the constant.

For each of the finitely many other primes, $r\asymp\log X$ and the AP fixes only $a=v_p(Q)$ digits. Taking $J=\lfloor r/(20h)\rfloor$, the event that any window term is divisible by $p^J$ has probability $O_{Q,h}(p^{a-J}+1/X)$. Outside that event the demand is at most $h(J-1)\le r/20$. The $r-a$ uniform extension digits each force a carry with probability at least $1/3$, and the AP probabilities for unions of extensions differ from uniform by a bounded multiplicative factor. This yields $O_{Q,h}(e^{-c_h r}+1/X)$. The bounded reciprocal-prime mass of each band controls the weighted tail by a constant times $\sum_{r>M}(r+1)e^{-cr}$, with vanishing contribution from the finitely many exceptional primes. Hence $\mathbb E S_i\to2$.

If a counted prime has $t=t_p>1/2$, it is unique in this range. Cauchy–Schwarz applied to the other primes shows
$$
S_i-N_i^2\ge\frac{(N_i t-1)^2}{t(1-t)}.
$$
The formula remains valid if $N_i=1$, when the right-hand side and left-hand side coincide. Minimizing over the positive integers gives $N_i=2$ for $1/2<t\le2/3$, and $N_i=1$ for $2/3\le t<1$. The resulting lower bound on $S_i-N_i^2$, extended as zero for $t=1/2,1$ and when there is no counted prime above $\sqrt X$, is a bounded continuous exponent weight on the first band. Its expected limit is
$$
D=\int_{1/2}^{2/3}\frac{(2t-1)^2}{t^2(1-t)}\,dt+
\int_{2/3}^{1}\frac{1-t}{t^2}\,dt
=1+\log(27/64)=0.1369537826\ldots.
$$
Writing $\mu=\sum_{m\ge1}2^{1-m}\log(1+1/m)$, this proves
$$
\limsup \operatorname{Var}(N_i)\le 2-D-\mu^2
=0.8314650445\ldots.
$$

## Distinct offsets in smaller-prime exponent rectangles

For distinct offsets $i,j$, let $I,J$ be exponent intervals in bands $m,\ell$, respectively, and let $N_{i,I},N_{j,J}$ be the corresponding counts. For integers $1\le r\le m\$, $1\le s\le\ell$ with $r\sup I+s\sup J<1$,
$$
\limsup \mathbb E[N_{i,I}N_{j,J}]
\le 2^{2-r-s}\int_I\frac{dt}{t}\int_J\frac{du}{u}.
$$
Indeed the primes are distinct for large $X$, since any common prime must divide $i-j$. Outside the square-divisor exceptional event of probability $o(1)$, unpaid primes must have zero carries at all levels. Retain just the first $r$ and $s$ levels. The densities modulo $p^r$ and $q^s$ multiply by the Chinese remainder theorem with relative AP counting error $O_Q(p^r q^s/X)=o(1)$ uniformly. Both band counts are deterministically bounded by their band indices, so the square-divisor event contributes $o(1)$. Mertens gives the stated upper bound. For whole bands $m,\ell\ge2$ one may take $r=\lfloor m/2\rfloor$, $s=\lfloor \ell/2\rfloor$, initially trimming their top edges and then restoring them using the first-moment edge estimates and the deterministic count bounds. Subdivision permits adaptation of $r,s$ to exponent subintervals.

## Distinct offsets with two very large prime factors

For $0<\eta_i,\eta_j<1/2$, set $\delta=1-\eta_i-\eta_j>0$. For $X$ sufficiently large in terms of $Q$ and with $\delta\log X$ larger than a sufficiently large absolute constant, the probability of simultaneously finding prime divisors $p>X^{1-\eta_i}$ of $n-i$ and $q>X^{1-\eta_j}$ of $n-j$ is
$$
\ll_{Q,|i-j|}\frac{(\eta_i+1/\log X)(\eta_j+1/\log X)}{\delta^2}+O_Q(X^{-7\delta/10}).
$$
More explicitly the probability is at most a constant depending only on $Q,d$ times the first term plus a constant depending only on $Q$ times the error term. In this exponent range both primes are automatically unpaid for all sufficiently large $X$ at fixed $\eta_i,\eta_j$, and each offset has at most one. Thus the same bound controls their cross moment.

Put $d=|i-j|$ and write $n-i=ap$, $n-j=bq$, so $a\le X^{\eta_i}$, $b\le X^{\eta_j}$, and $g=(a,b)\mid d$. For an upper bound drop the AP restriction, then normalize the count by the original sample size. For fixed $a,b$ admitting solutions, writing $A=a/g$, $B=b/g$, all solutions have $p=p_0+Bk$, $q=q_0+Ak$ on an integer interval of length at most $gX/(ab)+1$. The determinant of these two linear forms is, up to sign, $d/g$. Consequently for every prime $\lambda\nmid 2abd$, the two forms give exactly two forbidden residues modulo $\lambda$. Let $z=X^{\delta/20}$. The sought primes exceed $z$.

For completeness, the standard Selberg upper-bound sieve for these two residues gives, for an interval of length $L$, an upper bound $L/G(z)+O(z^6)$, where
$$
G(z)=\sum_{e\le z,\ (e,2abd)=1}\mu(e)^2\prod_{\lambda\mid e}\frac{2}{\lambda-2}.
$$
Indeed the Selberg weights $\lambda_e$ have absolute value at most $\prod_{\lambda\mid e}(1-2/\lambda)^{-1}\le e$. The square of the divisor-weight sum is an upper bound on the sifted indicator, and the error from counting the forbidden residue intersections is bounded by $\sum_{e,f\le z} ef\,2^{\omega([e,f])}\ll z^6$. To verify the weights and main term, work on the squarefree integers with no prime divisor of $2abd$. Write $u(e)=2^{\omega(e)}/e$ and $v(e)=\prod_{\lambda\mid e}2/(\lambda-2)$. The identity
$$
u([e,f])=u(e)u(f)\sum_{k\mid(e,f)}1/v(k)
$$
diagonalizes the main quadratic form as $\sum_{k\le z}y_k^2/v(k)$ with $y_k=\sum_{e\le z,\,k\mid e}\lambda_e u(e)$. Möbius inversion gives the constraint $\lambda_1=\sum_{k\le z}\mu(k)y_k=1$. Choosing $y_k=\mu(k)v(k)/G(z)$ yields main term $1/G(z)$. The inverse formula gives
$$
|\lambda_e|=\frac{v(e)}{u(e)}\frac{1}{G(z)}
\sum_{\substack{k\le z/e,\ (k,e)=1\\k\ \text{squarefree},\ (k,2abd)=1}}v(k)
\le\frac{v(e)}{u(e)},
$$
as used in the error bound.

For $F(v)=\prod_{\lambda\mid v,\ \lambda>2}(1-2/\lambda)^{-1}$, positivity and splitting off the primes dividing $abd$ show that removing their coprimality restriction increases $G(z)$ by a factor at most $F(abd)$. The unrestricted sum is $\gg\log^2 z$. To see this, use the weights $2^{\omega(e)}/e$ over squarefree odd integers whose prime divisors are at most $y=z^c$, for a sufficiently small absolute $c>0$. Their untruncated mass is $\prod_{3\le\lambda\le y}(1+2/\lambda)\asymp\log^2 y$ by Mertens. Under the corresponding normalized distribution the expectation of $\log e$ is $\sum_{3\le\lambda\le y}2\log\lambda/(\lambda+2)\ll\log y$, by partial summation and the prime number theorem upper bound. Markov's inequality ensures positive mass on $e\le z$. This proves $G(z)\gg\log^2 z/F(abd)$.

Finally, $F(abd)\le F(a)F(b)F(d)$, and
$$
\sum_{a\le U}F(a)/a\ll 1+\log U.
$$
The latter follows by expanding $F(a)=\sum_{v\mid a}f(v)$, where $f$ is supported on squarefree odd integers and $f(\lambda)=2/(\lambda-2)$ on odd primes. The bound follows from convergence of $\sum_v f(v)/v$. Since $X/(ab)\ge X^\delta$, the main term is bounded upon summation by $O_d(X(1+\eta_i\log X)(1+\eta_j\log X)/\log^2 z)$. The sum of sieve errors is $O(X^{1-\delta}z^6)$. Normalization by $X/(2Q)+O(1)$ gives the assertion.

## Exact top-band reduction

Let $P^+(a)$ be the largest prime factor of $a$, with $P^+(1)=1$. The band-one count equals $1-\mathbf 1_{P^+(n-i)\le\sqrt X}$ outside an event of probability $o(1)$, since primes $p>\sqrt{2X}$ dividing $n-i$ are automatically unpaid and the reciprocal-prime mass of $(\sqrt X,\sqrt{2X}]$ tends to zero. Thus
$$
\mathbb E[N_{i,1}N_{j,1}]
=2\log 2-1+\Pr\big(P^+(n-i)\le\sqrt X,\ P^+(n-j)\le\sqrt X\big)+o(1).
$$
The one-offset means give the bounds $2\log2-1+o(1)\le\mathbb E[N_{i,1}N_{j,1}]\le\log2+o(1)$. The exact top-band limit reduces to the shifted square-root-smoothness correlation on the fixed progression.


## Exact small cases

Run `python check.py` for two finite intervals. The script evaluates the central binomial coefficient as an integer and compares its prime valuations directly with those of the window product. It prints the exact rational mean and variance at each offset. It also checks the log-budget inequalities numerically and obtains the high-cutoff endpoint sets independently by enumerating complementary factors with trial-division primality. The two joint cutoff counts are $15$ and $16$, respectively.
