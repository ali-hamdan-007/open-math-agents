# Sieving the parameter in a smooth window for Erdős 396

Fix $h\ge1$. Write $W_h(n)=\prod_{i=0}^{h-1}(n-i)$ and $L=\log n$. A prime is paid if its valuation in $W_h(n)$ is at most its valuation in $\binom{2n}{n}$.

There are arbitrarily large endpoints $n$ and cutoffs $z$ such that all primes through $z$ are paid and
$$
\begin{aligned}
\log z
 &=L\exp\left(-(1+o(1))\frac{\log L}{\log\log L}\right),\\
\log P^+(W_h(n))
 &\le \left(e^{-\gamma/h}+o(1)\right)
 \frac{L}{(\log\log L)^{1/h}} .
\end{aligned}
$$
All logarithms are natural and the limit fixes $h$. The proof excludes every prime in a growing interval below $z$ from dividing the window at all.

## Construction and local conditions

Take a sufficiently large integer $T$ and set $W=\log T$ and $y=\log W/\log\log W$. Partition the primes at most $y$ by assigning each in increasing order to a bin of minimum current weight, with prime weight $-\log(1-1/p)$ and ties broken by bin index. Use $h$ bins and let $d_j$ be the product in bin $j$. Set $D=\prod_j d_j$, $A=hD$, $U=(2A)^2$, and $Q=\prod_{p\le U}p$, the latter over primes.

The bin spread starts bounded by $\log 2$ and tends to zero. Each assignment adds at most $\log 2$ to a bin of minimum weight, so the spread never exceeds $\log 2$. Since the total weight diverges, every bin's weight tends to infinity and every bin is updated infinitely often. After every bin has received an update of weight at most $\delta$, and all later weights are also at most $\delta$, the last update to any current maximum added at most $\delta$ to a then-minimum. The other bins now have at least that then-minimum, so the spread is at most $\delta$. By Mertens's prime product theorem and the prime number theorem,
$$
\lambda:=\max_j\frac{\varphi(d_j)}{d_j}
=\frac{e^{-\gamma/h}+o(1)}{(\log y)^{1/h}},\qquad
\log D=(1+o(1))y,\qquad \log Q=O_h(D^2).
$$
The exponent partition and cyclotomic factorization are based on the Balog–Wooley smooth-window construction. [Balog and Wooley, Lemma 2.1 and Theorem 2](https://www.math.purdue.edu/~twooley/publ/1998%20consec.pdf)

For $q\le h$ prime, take the least $e_q\ge1+\max(\lfloor\log_q h\rfloor,v_q(h!))$ subject to $e_q\equiv v_q(j)\pmod{d_j}$ for $1\le j\le h$. Pairwise coprimality of the $d_j$ gives these exponents by the CRT. Each one is at most $D+O_h(1)$, so $M_0=\prod_{q\le h}q^{e_q}$ has $\log M_0=O_h(D)$. For integers $t\in[T,2T)$ set $M=M_0(Qt)^D$ and $n=M-1$.

Every prime $p\le U$ is paid for every $t$. If $e=v_p(M)$, then $p^e>h$ and $e\ge v_p(h!)$, by $M_0$ for $p\le h$ and by $Q$ for $h<p\le U$. It follows that $v_p(M-j)=v_p(j)$ for every $1\le j\le h$. The window demand is exactly $v_p(h!)$. The residue of $M-1$ modulo $p^s$ is $p^s-1$ for $1\le s\le e$, giving at least $e$ carries and the desired supply.

For primes $p>U$, exclude every residue $t\bmod p$ for which some $M_0(Qt)^D-j$ vanishes modulo $p$. There are $\rho(p)\le h\gcd(D,p-1)\le A$ such residues. Indeed $M_0Q$ is a unit modulo $p$, every $j$ is nonzero modulo $p$, and a nonzero $D$-th power equation in the cyclic group modulo $p$ has zero or $\gcd(D,p-1)$ roots. The residue zero is always allowed. Also $\rho(p)/p<1/2$. If all these residues are avoided for $U<p\le z$, those primes have no window demand.

## Bounding the number of excluded candidates

Let $H=h\tau(D)$, where $\tau$ counts positive divisors, and take
$$
z=\exp\left(\frac{W}{800H\log W}\right),\qquad
J=\text{the least odd integer at least }128H\log W .
$$
We have $D=W^{o(1)}$ and $H=W^{o(1)}$ because $\log D\sim y=o(\log W)$ and $\log\tau(D)=\pi(y)\log 2=o(y)$. In particular $z>U$ eventually.

For each $l\mid D$, Brun–Titchmarsh in the form $\pi(x;l,1)\le2x/(\varphi(l)\log(x/l))$ gives $\pi(x;l,1)\le4x/(\varphi(l)\log x)$ for $x\ge U$, since $l\le\sqrt U$. The same bound for $l=1$ follows from the prime number theorem for large $U$. Partial summation bounds the sum of $1/p$ over $U<p\le z$ with $p\equiv1\pmod l$ by $4(1+\log\log z)/\varphi(l)$ for large $T$. Using $\gcd(D,p-1)=\sum_{l\mid D,\,l\mid p-1}\varphi(l)$ gives
$$
S:=\sum_{U<p\le z}\frac{\rho(p)}p
\le 4H(1+\log\log z)\le 8H\log W .
$$
[Lenstra and Pomerance, Brun–Titchmarsh inequality, Lemma 11.1](https://pure.mpg.de/rest/items/item_3185527_3/component/file_3451085/content)

For a subset of the sieving primes with product $b$, the number of $t\in[T,2T)$ that are excluded at all primes in that subset is
$$
T\prod_{p\mid b}\frac{\rho(p)}p
+O\left(\prod_{p\mid b}\rho(p)\right).
$$
This follows by counting each of the CRT residue classes, with absolute error at most one per class. Applying odd-order Bonferroni through order $J$ gives a lower bound for the number that avoid all exclusions. In its main term, the full untruncated product is
$$
V=\prod_{U<p\le z}\left(1-\frac{\rho(p)}p\right)\ge e^{-2S},
$$
using $\log(1-x)\ge-2x$ for $0\le x\le1/2$. The difference between the main term divided by $T$ and $V$ is at most
$$
\sum_{k>J}\frac{S^k}{k!}
\le 2\left(\frac{eS}{J+1}\right)^{J+1}
\le \frac14 e^{-2S}.
$$
The first inequality uses $\sum_{k>J}S^k/k!$ bounded by twice its first term, as $J+1\ge16S$, followed by $k!\ge(k/e)^k$. For the second, $eS/(J+1)\le e/16<1/4$ and $2S\le (J+1)/8$. The accumulated absolute error in the integer counts is at most
$$
\sum_{k=0}^J (Az)^k\le (2Az)^{J+1}
  =\exp\bigl((0.16+o(1))W\bigr).
$$
The asymptotic holds because $(J+1)\log z=(0.16+o(1))W$ and $(J+1)\log(2A)=o(W)$. On the other hand $Te^{-2S}=\exp(W-o(W))$. The lower bound is strictly positive for every sufficiently large integer $T$. Choosing the least survivor makes the construction deterministic.

One can omit Brun–Titchmarsh by taking $U=2A$, $H=A$ and using $S\le A\sum_{p\le z}1/p\le 8A\log W$, with the same truncation proof. This yields the displayed $\log z$ asymptotic with $2+o(1)$ in place of $1+o(1)$.

## Size and smoothness of every surviving endpoint

For all $t\in[T,2T)$,
$$
L=\log n=D(W+O_h(D^2))=(1+o(1))DW .
$$
The normalized error includes $\log Q=O_h(D^2)$, $(\log M_0)/D=O_h(1)$, and $\log(t/T)=O(1)$. Since $D=W^{o(1)}$, the error is $o(W)$. The definition of $z$ gives
$$
\log(L/\log z)=\log D+\log\tau(D)+\log\log W+O_h(1)
=(1+o(1))y.
$$
Here $\log\tau(D)=o(y)$ and $\log\log W=o(y)$. Also $\log L\sim\log W$, so $y\sim\log L/\log\log L$.

The exponent congruences give $M/j=B_j^{d_j}$, since $(Qt)^D$ preserves each congruence. Thus
$$
M-j=j\prod_{d\mid d_j}\Phi_d(B_j).
$$
As $B_j\ge(M/h)^{1/D}$, the roots-of-unity bound yields
$$
\log|\Phi_d(B_j)|
\le\varphi(d)\log(B_j+1)
\le\lambda\log M+D\exp\left(-\frac{\log(M/h)}D\right).
$$
The last error is $o(1)$ since $\log(M/h)/D\sim W$. All primes from $j$ are at most $h$. For large $T$, $\log h$ is smaller than the cyclotomic ceiling, and $\log M=L+o(1)$. Finally $\log y\sim\log\log L$, which gives the claimed largest-factor bound.

In fact, every $(M-j)/j$ is $z$-rough: the primes through $U$ have exactly the valuations arising from $j$, and the sieve excludes the primes between $U$ and $z$. The sieve controls primes only through $z$. The interval between $z$ and the cyclotomic ceiling still permits prime divisors whose carries are unverified.
