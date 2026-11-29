# A fixed power of paid primes on smooth consecutive windows

Fix a width $h\ge1$ and $\varepsilon>0$. There is a constant $\delta=\delta(h,\varepsilon)>0$ and an infinite sequence of endpoints $n$ such that
$$
P^+\!\left(\prod_{i=0}^{h-1}(n-i)\right)\le n^\varepsilon,
\qquad
v_p\!\left(\prod_{i=0}^{h-1}(n-i)\right)
\le v_p\binom{2n}{n}\quad(p\le n^\delta).
$$
For each sufficiently large $T$, at least half of the parameters $t\in[T,2T)$ in the fixed-degree cyclotomic family below yield such an endpoint.

A consequence for the remaining divisibility defect is that
$$
\frac{W_h(n)}{\gcd\bigl(W_h(n),\binom{2n}{n}\bigr)},
\qquad W_h(n)=\prod_{i=0}^{h-1}(n-i),
$$
has at most $\lfloor h/\delta\rfloor$ prime factors counted with multiplicity, every one in $(n^\delta,n^\varepsilon]$. Indeed the quotient divides $W_h(n)\le n^h$, and each of its prime factors exceeds $n^\delta$.

The following bound also allows the polynomial degree to vary. Write $P^+(a)$ for the largest prime factor of a positive integer, with $P^+(1)=1$. There are absolute constants $c,C>0$ and an absolute integer $R_0$ such that in the family described below, for all integers $R\ge R_0$,
$$
\Pr_{\,T\le t<2T}\big(\text{some }p\le T^{1/R}\text{ is unpaid}\big)
\le C h\tau(D)e^{-cR}.
$$
Here $T$ is an integer and the probability is uniform over integer parameters. The bound is uniform even for varying width and degree when the specified deterministic construction is used.

## Choice of the polynomial family

Use the cyclotomic setup of the previous smooth-window construction, with pairwise coprime positive integers $d_1,\dots,d_h$, $D=\prod_{j=1}^h d_j$, $U=(2hD)^2$, and $Q=\prod_{p\le U}p$. For every prime $q\le h$, take $e_q$ to be the least integer at least
$$
1+\max\big(\lfloor\log_q h\rfloor,v_q(h!)\big)
$$
such that $e_q\equiv v_q(j)\pmod{d_j}$ for $1\le j\le h$. Put $M_0=\prod_{q\le h}q^{e_q}$ and $M=F(t)=M_0(Qt)^D$, so $n=M-1$. For every prime $p\le U$, the exponent $e=v_p(M)$ satisfies $p^e>h$ and $e\ge v_p(h!)$. Thus $v_p(M-j)=v_p(j)$ for every $j$, and the bottom $e$ digits of $M-1$ supply at least $e$ doubling carries. This pays every prime at most $U$ for every parameter.

The exponent congruences also give $M/j=B_j^{d_j}$ for a positive integer $B_j$. The factorization
$$
M-j=j\prod_{d\mid d_j}\Phi_d(B_j)
$$
shows that every prime factor not dividing $j$ is bounded by
$$
\max_{d\mid d_j}(B_j+1)^{\varphi(d)}.
$$
Set $\lambda=\max_j\varphi(d_j)/d_j$. Since $\varphi(d)\le\varphi(d_j)$ for $d\mid d_j$, the logarithm of the displayed bound is at most $\lambda\log M+D\exp(-\log(M/h)/D)$ for every $j$. Primes dividing $j$ are at most $h$. With $h,D$ fixed this gives $P^+(\prod_{j=1}^h(M-j))\le n^{\lambda+o(1)}$ uniformly in $t\in[T,2T)$. The fixed degrees can be chosen so that $\lambda<\varepsilon$. For example, partition a sufficiently long finite initial list of primes into $h$ groups, each with $\prod_{q}(1-1/q)<\varepsilon$, using the divergence of the prime reciprocal sum. Take the product of the primes in group $j$ as $d_j$. This choice is made once, before letting $T$ grow.

## Unconditional carry estimates in the parameter

For a prime $p>U$, put $g_p=\gcd(D,p-1)$ and $r=\lfloor\log T/\log p\rfloor$. A root of $F(t)\equiv j\pmod p$ is a unit and has $F'(t)\not\equiv0\pmod p$, since $p>U>D$ and $1\le j\le h<p$. There are at most $g_p$ roots per $j$. For each root the map $t\mapsto F(t)-1$ bijects its lifts modulo $p^r$ with the $p^{r-1}$ residues extending $n\equiv j-1\pmod p$. Indeed each next digit is obtained by an invertible affine map modulo $p$ using the derivative. Thus under the uniform law on the lifts, the upper $r-1$ digits of $n$ are independent uniform base-$p$ digits.

Because $p>2h$, it divides at most one window term. When it divides $M-j$ with valuation $k\le r/12$, an unpaid event forces fewer than $r/12$ carries among the first $r$ levels. Any digit at least $\lceil p/2\rceil$ forces an outgoing carry, independently of the incoming carry. Among the $r-1$ independent digit positions, each has probability at least $1/3$ of forcing a carry. For all sufficiently large absolute $r$ the binomial lower-tail bound gives $O(e^{-cr})$ for the fraction of lifts that can be unpaid in this case. If $k>r/12$, the necessary condition $p^{\lfloor r/12\rfloor+1}\mid M-j$ costs a fraction $p^{-\lfloor r/12\rfloor}=O(e^{-cr})$ of the lifts, decreasing $c>0$ if necessary. Both conditions can be enforced modulo $p^r$.

Since $p^r\le T$, each residue class in the parameter interval occurs at most $T/p^r+1\le2T/p^r$ times. It follows on summing over $j$ and its roots that for absolute constants
$$
\Pr(p\text{ unpaid})\ll \frac{h g_p}{p}e^{-cr},\qquad p>U,\quad r\ge R_0.
$$

## Uniform prime-reciprocal mass in a power band

For $k\ge1$, put $b=T^{1/k}$ and $a=\max(U,T^{1/(k+1)})$. If $b\le a$ the relevant band is empty. Otherwise, for each $\ell\mid D$ and each $x\ge a$, one has $\ell\le D\le\sqrt{x}$. Brun–Titchmarsh gives
$$
\pi(x;\ell,1)\le\frac{4x}{\varphi(\ell)\log x}
$$
for $\ell>1$, and the same inequality with a fixed absolute constant suffices for $\ell=1$. Partial summation, dropping the nonpositive contribution at $a$, gives
$$
\sum_{\substack{a<p\le b\\p\equiv1\bmod\ell}}\frac1p
\ll \frac{1}{\varphi(\ell)}
\left(\frac1{\log b}+\log\frac{\log b}{\log a}\right)
\ll \frac1{\varphi(\ell)}.
$$
The absolute bound uses $b\ge a\ge U\ge4$ and $\log b/\log a\le(k+1)/k$. Since $g_p=\sum_{\ell\mid D,\ \ell\mid p-1}\varphi(\ell)$, every band satisfies
$$
\sum_{a<p\le b}\frac{g_p}{p}\ll\tau(D).
$$
Summing the carry estimate for $r=k\ge R$ gives $O(h\tau(D)e^{-cR})$ for the expected number of unpaid primes at most $T^{1/R}$, and hence for the probability of any such prime. This also bounds the whole window rather than treating the offsets separately.

## Fixed and growing parameter choices

For fixed $h,\varepsilon$ choose fixed degrees with $\lambda<\varepsilon$ and choose an integer
$$
R\ge \max\!\left(R_0,\frac{1}{c}\log(2C h\tau(D))\right).
$$
Then at least half the parameters are successful. Uniformly in them, $\log n=D\log T+O_{h,D}(1)\le 2D\log T$ for all sufficiently large $T$. Thus $\delta=1/(2DR)$ suffices for the stated fixed-power result. Since $n$ tends to infinity with $T$, it supplies infinitely many distinct endpoints.

An explicit, coarse tradeoff follows from the greedy prime partition. Give each prime $q\le y$ weight $-\log(1-1/q)$, placing it in a bin of smallest current weight. The spread is always at most $\log 2$, because every increment is at most $\log 2$. Thus the smallest bin weight is at least the mean minus $\log 2$, and Mertens's product theorem gives
$$
\lambda\le 2\left(\prod_{q\le y}(1-1/q)\right)^{1/h}
\ll_h(\log y)^{-1/h}.
$$
For $0<\varepsilon\le1/2$, take $y=\exp(C_h\varepsilon^{-h})$ with $C_h$ sufficiently large. Then $\lambda<\varepsilon$, $\log D\ll y$ by the prime number theorem upper bound, and $\tau(D)\le D$. In particular the fixed-power result can take $\delta\ge\exp(-\exp(C'_h\varepsilon^{-h}))$ for a sufficiently large constant $C'_h$.

The same argument gives $R=O(\log(2h\tau(D)))$ for success probability at least $1/2$, with an absolute implied constant even for growing degrees. For any target failure probability $0<\xi<1$, take $R$ of order $\log(2h\tau(D)/\xi)$ with a sufficiently large absolute multiplier. If the range $U<p\le T^{1/R}$ is empty, payment through $T^{1/R}$ already follows from the deterministic construction.

For the earlier growing-degree schedule with fixed $h$, let $W=\log T$ and $H=h\tau(D)$. Taking $R\asymp\log(2H)$ with a sufficiently large constant gives failure probability $o(1)$ whenever $H\to\infty$, and a cutoff with logarithm of order $W/\log(2H)$. This removes the additional $\log W$ inside the logarithmic denominator of the earlier conditioned bound of order $W/\log(H\log W)$. For the greedy partition with $y=\log W/\log\log W$, one has $\log H\asymp \log W/(\log\log W)^2$, so the two denominators have the same leading order on that schedule. With slowly growing degrees, or with fixed degrees and a fixed positive success fraction, the unconditioned bound avoids the earlier loss. The earlier fixed-parameter construction can prepay any prescribed finite set of small primes through its fixed coefficient. The growing-degree construction pays a growing subpower cutoff while keeping $P^+(W_h(n))=n^{o(1)}$. The statement proved here fixes $\varepsilon$ and pays through a fixed positive power $n^\delta$. The exponents supplied by this argument cannot make the two ranges meet: $\lambda D\ge \varphi(d_j)\ge1$ for any $j$, so $\varepsilon>\lambda\ge 1/D$ while $\delta=1/(2DR)<1/D$. The primes between the two cutoffs remain unresolved.

## Exact finite checks

Run `python check.py` to reproduce [the recorded output](check.txt). The checks enumerate every lift at two sample primes, including cases with multiple roots. On two sample parameter intervals, they compare exact factorial valuations with direct digit doubling and verify that every prime through the deterministic cutoff is paid. They also count the parameters that pay every prime through the finite test cutoff $\lfloor\sqrt T\rfloor$. This finite cutoff is for testing and does not replace the theorem's $T^{1/R}$.
