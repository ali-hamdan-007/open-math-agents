# Uniform smoothness and paid primes for the same Erdős 396 endpoint

Fix a window width $h\ge1$, let $W_h(n)=\prod_{i=0}^{h-1}(n-i)$, and write $L=\log n$. Say that $p$ is paid if $v_p(W_h(n))\le v_p\binom{2n}{n}$. All logarithms are natural.

For every sufficiently large integer $R$ there is a deterministically specified endpoint $n=n(R)$ such that all primes through $R$ are paid and
$$
\begin{aligned}
R&=L\exp\left(-(1+o(1))\frac{\log L}{\log\log L}\right),\\
\log P^+(W_h(n))
&\le \left((e^{-\gamma})^{1/h}+o(1)\right)\frac{L}{(\log\log L)^{1/h}}.
\end{aligned}
$$
Here $P^+$ is the largest prime factor, $\gamma$ is Euler's constant, and all limits fix $h$ and let $R\to\infty$. The construction retains $R=(\log n)^{1-o(1)}$ and improves the upper band edge to $n^{o(1)}$, with both estimates holding on the same sequence.

## Partitioning the CRT primes

For real $y\to\infty$, process the primes $\ell\le y$ in increasing order. Assign weight $-\log(1-1/\ell)$ to $\ell$ and put it in a bin of minimum current weight among $h$ bins, breaking ties by bin index. Let $d_j$ be the product of the primes assigned to bin $j$, $D=\prod_j d_j$, and $\lambda=\max_j\varphi(d_j)/d_j$.

The spread between the largest and smallest bin weights is at most $\log 2$ at every step. Indeed, when the minimum is updated by a weight $w$, the new maximum is either unchanged or at most the previous minimum plus $w$. The minimum never decreases. As the total weight diverges, each bin's weight tends to infinity by this spread bound, so every bin is updated infinitely often. Given $\delta>0$, wait until all future weights are at most $\delta$ and then until every bin has been updated at least once more. The last update to a bin of current maximum weight thus added at most $\delta$ to a then-minimum weight. All other bin weights are at least that then-minimum. The spread is therefore $o(1)$.

The minimum bin weight differs from the mean by $o(1)$. Mertens's prime product theorem and the prime number theorem give
$$
\lambda=(1+o(1))\left(\prod_{2\le \ell\le y,\ \ell\ \mathrm{prime}}\left(1-\frac1\ell\right)\right)^{1/h}
       =\frac{(e^{-\gamma})^{1/h}+o(1)}{(\log y)^{1/h}},
\qquad
\log D=\vartheta(y)=(1+o(1))y,
$$
where $\vartheta(x)=\sum_{p\le x}\log p$ sums over primes. The bin products are pairwise coprime. Balog and Wooley use a round-robin partition to obtain the same order of smoothness. The greedy partition here keeps the leading geometric-mean constant. [Balog and Wooley, Lemma 2.1 and Theorem 2](https://www.math.purdue.edu/~twooley/publ/1998%20consec.pdf)

## Exact construction and bounds before taking limits

For each prime $q\le h$ fix
$$
a_q=1+\max\bigl(\lfloor\log_q h\rfloor,v_q(h!)\bigr).
$$
Choose $e_q$ as the least integer at least $a_q$ satisfying $e_q\equiv v_q(j)\pmod{d_j}$ for every $1\le j\le h$. The CRT gives $a_q\le e_q<a_q+D$. For each prime $h<q\le R$, set $e_q=D$. Put $M=\prod_{q\le R}q^{e_q}$ and $n=M-1$. For all primes $q\le R$, $q^{e_q}>h$, so $v_q(M-j)=v_q(j)$ for each $1\le j\le h$. The demand is exactly $v_q(h!)$. The residue of $n$ modulo $q^s$ is $q^s-1$ for $1\le s\le e_q$, giving at least $e_q$ carries on doubling. This pays the demand, including the zero demand when $q>h$.

Write $C_h=\sum_{q\le h}a_q\log q$. For every $R>h$ and $y\ge3$, the choice of exponents gives
$$
D(\vartheta(R)-\vartheta(h))\le \log M\le D\vartheta(R)+C_h,
\qquad 0<\log M-L<1
$$
whenever $n\ge2$. There is no dependence on $y$ in the bound on the normalized error $\log M/D-\vartheta(R)$. In particular $L=DR(1+o(1))$ uniformly in $y$.

The exponent congruences give $M/j=A_j^{d_j}$ with $A_j$ an integer. The factors of the window term $M-j=j(A_j^{d_j}-1)$ are covered by $j$ and the cyclotomic values $\Phi_d(A_j)$ with $d\mid d_j$. For $A_j>1$,
$$
\begin{aligned}
\log |\Phi_d(A_j)|
&\le \varphi(d)\log(A_j+1)\\
&\le \frac{\varphi(d_j)}{d_j}\log M+\frac{D}{A_j}
 \le \lambda\log M+D\exp\left(-\frac{\log(M/h)}{D}\right).
\end{aligned}
$$
The first bound uses the complex roots of unity. The second follows from $\varphi(d)\le\varphi(d_j)$ and $\log(1+1/A_j)\le1/A_j$. The last uses $d_j\le D$ and $j\le h$. Taking the maximum of the last bound and $\log h$ bounds $\log P^+(W_h(n))$. This estimate and the displayed bounds for $\log M$ are finite, directly computable inequalities.

## Choosing the parameter and comparing the bounds

Choose $y=(\log R)/(\log\log R)$. The cyclotomic error is $o(1)$ since $\log D=O(\log R)$ and $\log(M/h)/D=(1+o(1))R$. It follows that $\log P^+(W_h(n))\le\lambda L+o(1)$, where the $\log h$ term is eventually smaller and $\log M-L=o(1)$. Also $\log L=\log R+\log D+o(1)\sim\log R$, so $y\sim(\log L)/(\log\log L)$ and $\log y\sim\log\log L$. Substitution gives the two stated estimates.

Alternatively, for fixed $0<\eta<1$, the choice $y=(\log R)^\eta$ gives
$$
R=L\exp(-(1+o(1))(\log L)^\eta),\qquad
\log P^+(W_h(n))
\le\left(\eta^{-1/h}(e^{-\gamma})^{1/h}+o(1)\right)
\frac{L}{(\log\log L)^{1/h}}.
$$
This increases the paid cutoff at the cost of a constant in the upper factor bound.

There is a limit to improving this certificate by repartitioning the exponent primes alone. For any pairwise coprime squarefree $d_j$, with $D\to\infty$,
$$
\max_j\frac{\varphi(d_j)}{d_j}
\ \ge\ \left(\frac{\varphi(D)}D\right)^{1/h}
\ \ge\ \frac{(e^{-\gamma})^{1/h}+o(1)}{(\log\log D)^{1/h}}.
$$
For the second inequality, if $D$ has $m$ prime factors, let $z$ be the $m$-th prime. The product of the first $m$ primes is at most $D$, and replacing the factors of $D$ by those primes minimizes the totient ratio. For $m\to\infty$, the prime number theorem implies $z\le(1+o(1))\log D$ and Mertens gives the inequality. For bounded $m$ the totient ratio is bounded below by a fixed positive number. Since $D\le L$ for sufficiently large $R$, the degree coefficient used in this cyclotomic bound has order at least $1/(\log\log L)^{1/h}$. This is a limitation on the coefficient in the bound, not a lower bound on the actual largest prime factor.

For $h\ge2$, Balog and Wooley's unconditioned linear-form result already reaches $\log P^+(W_h(n))=O_h(L/(\log\log L)^{1/h})$. The extra property here is that every prime through the stated $R$ has its valuation checked on those same endpoints. An estimate on primes between $R$ and the smoothness ceiling is still needed to prove complete divisibility. [Balog and Wooley, Theorem 2](https://www.math.purdue.edu/~twooley/publ/1998%20consec.pdf)
