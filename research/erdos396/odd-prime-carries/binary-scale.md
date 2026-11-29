# Fixed-prime tests at the shortest binary scale

Let $h$ tend to infinity and assume $b=v_2(h!)+O(1)$. Choose $n$ uniformly among
the integers in $[2^{b-1},2^b)$. For a fixed odd prime $p$, put
\[
D_p(n,h)=v_p\binom{2n}{n}-v_p\bigl(n(n-1)\cdots(n-h+1)\bigr),\qquad
\delta_p=\frac{\log2}{2\log p}-\frac1{p-1}.
\]
For every fixed $\epsilon>0$, there are positive $c,C$ such that, for all sufficiently large $h$,
\[
 \Pr\bigl(|D_p(n,h)/h-\delta_p|>\epsilon\bigr)\le C e^{-ch}.
\]
The local row passes exactly when $D_p\ge0$. Its probability of passing for $p=3,5$,
or failing for each fixed $p\ge7$, is exponentially small in $h$. These estimates
are unconditional on the binary row. They apply simultaneously to any fixed finite
set of these outcomes by a union bound on the exceptional events.

**Top digits.** Put $L=\lceil b\log_p2\rceil$ and first take $N$ uniformly on
$[0,p^L)$. Its $L$ base-$p$ digits are independent and uniform. Conditioning on
$2^{b-1}\le N<2^b$ costs at most $2p$ in any upper probability bound, since
$p^L< p\,2^b$. This also ensures $N\ge h$ for large $h$. Legendre's formula gives
$b=h+O(\log h)$ and $v_p(h!)=h/(p-1)+O_p(\log h)$.

**Doubling.** Write $X_j$ for the carry out of digit $j$ in $N+N$, indexing from
1 and taking $X_0=0$. Kummer's theorem gives $v_p\binom{2N}{N}=\sum_{j=1}^L X_j$,
with the carry out of the top digit included. The threshold for a uniform digit
shows
\[
 {\mathbb E}[X_{j+1}\mid X_j]=\frac{p-1}{2p}+\frac{X_j}{p},
 \qquad {\mathbb E}[X_j]=\frac{1-p^{-j}}2 .
\]
Hence the sum $Z$ has expectation $L/2+O_p(1)$. Reveal the digits from low to high.
After the first $j-1$ are fixed, varying digit $j$ changes the conditional expected
total by at most $1+p^{-1}+\cdots+p^{-(L-j)}\le p/(p-1)$: the immediate carry
changes by at most one, and each further expected difference contracts by $1/p$.
The Doob martingale for $Z$ therefore has increments of absolute value at most
$p/(p-1)$. Azuma's inequality gives
\[
 \Pr(|Z-{\mathbb E}Z|\ge t)\le
 2\exp\!\left(-\frac{t^2}{2L(p/(p-1))^2}\right).
\]

**Subtracting the window.** For $N\ge h$, the demand equals
$v_p(h!)+v_p\binom Nh$. The latter valuation is the number of borrows in
subtracting $h$ from $N$, by Kummer's theorem. Put $\ell=\lfloor\log_p h\rfloor+1$.
At most $\ell$ borrows leave the lowest $\ell$ positions. Above those positions the
digits of $h$ are zero, so a borrow propagates only through consecutive zero digits
of $N$ immediately above position $\ell$. If there are at least $\ell+t$ borrows,
those first $t$ upper digits must all vanish. On the full $L$-digit cube this has
probability $p^{-t}$ for integer $0\le t\le L-\ell$; for larger $t$ the event is
empty. This bounds the event intersected with $N\ge h$ without defining a
binomial valuation at $N<h$.

Thus, except on a set of exponentially small interval probability, the doubling
valuation is within $\epsilon h/3$ of $L/2$ and the additional demand above
$v_p(h!)$ is at most $\epsilon h/3$. The deterministic quantity $L/2-v_p(h!)$
differs from $h\delta_p$ by $O_p(\log h)$. This proves the claimed concentration.
Finally $(x-1)/\log x$ increases for $x>1$, and $2^{p-1}<p^2$ for $p=3,5$,
while $2^6>7^2$. Hence $\delta_p<0$ for $3,5$ and $\delta_p>0$ for primes at
least 7.

The supplied desk brief already records the complement-carry identity, a
near-minimal binary endpoint count, and a different polynomial-family estimate.
It does not state this fixed-prime exponential dichotomy on an unrestricted binary
interval. The dichotomy gives no conditional estimate on the sparse binary-paid
endpoints and no arbitrary-width witness.

## Simultaneous odd primes from 7 upwards

Write $X=2^b$, $A=(\log X)\log2$, and choose $Y$ in the range
$h^2<Y<X^{1/2}$. Put $H=A/\log Y$. The probability that some prime
$7\le p\le Y$ fails tends to zero for
\[
 Y=\exp\!\left(\frac{(\log2)^2 h}{\log h}\right).
\]
It also tends to zero for the slightly larger cutoff
\[
 Y=\exp\!\left(\frac{A}{\log h-\log\log h+w(h)}\right)
 \quad\text{when } w(h)\to\infty,\quad w(h)=o(\log h).
\]
Both conclusions also hold for smaller cutoffs by inclusion. No independence
of rows is needed. All logarithms here are natural.

**Primes at most $h^2$.** The preceding theorem handles 7. For $11\le p\le h^2$,
use $L=\lfloor\log_p X\rfloor$. Every collection of bottom $L$-digit strings
has probability at most three times its uniform probability on the full digit cube:
each possible residue occurs at most $X/(2p^L)+1$ times in the interval.
Uniformly in this range,
\[
 v_p(h!)\le h/(p-1)\le 0.35L
\]
eventually. In fact $\log p/(p-1)\le\log11/10$,
$\log X=h\log2+O(\log h)$, and the floor loses at most one from
$\log_p X\gg h/\log h$. The limiting upper ratio is
$\log11/(10\log2)<0.35$.

Set $M_p=\max_{0\le i<h}v_p(n-i)$. At each exponent $j\le M_p$, at most
$\lfloor h/p^j\rfloor+1$ terms of the window are divisible by $p^j$.
Hence the demand is at most $v_p(h!)+M_p$. For $t=\lceil0.05L\rceil$,
a union over offsets gives
\[
 \Pr(M_p\ge0.05L)\le h(p^{-t}+2/X).
\]
Since $p^t\ge (X/p)^{0.05}$, this probability is exponentially small in $h$,
uniformly for these primes. Every digit at least $(p+1)/2$ forces a carry on
doubling, independently of the incoming carry. With uniform bottom digits the
number of such digits is binomial with mean $L(p-1)/(2p)\ge5L/11$.
A Chernoff bound gives probability $O(e^{-cL})$ of having fewer than $0.40L$
such digits, with absolute $c>0$; the incomplete interval costs at most the
factor three above. Outside these exceptional events the row passes. Summing
over at most $h^2$ primes gives $O(h^2 e^{-c' h/\log h})$ for this band.

**Primes above $h^2$.** First discard endpoints having $p^2\mid n-i$ for some
$h^2<p\le Y$, $0\le i<h$. Counting residues and summing gives exceptional
probability
\[
 O\left(h\sum_{k>h^2}k^{-2}+hY/X\right)=O(h^{-1}+hY/X).
\]
For every remaining endpoint the valuation demand at such a prime is at most
one, since $p>h$. Failure thus requires $n\bmod p<h$ and zero doubling carries.
Among the bottom $L=\lfloor\log_p X\rfloor$ digits the bottom digit has at most
$h$ choices, and the other digits must be at most $(p-1)/2$. The same factor-three
comparison with uniform digits yields
\[
 \Pr(n\bmod p<h,\ \text{zero carries})
 \le \frac{3h}{p}\left(\frac{p+1}{2p}\right)^{L-1}
 \ll \frac hp\, e^{-A/\log p}.
\]
Here $(1+1/p)^{L-1}$ is bounded uniformly since $p>h^2$; the floor in $L$ loses
at most another constant factor.

**Summing near the cutoff.** For the two cutoffs claimed above,
$1\ll H\asymp\log h$ and $Y>\exp(\sqrt A)$. Write $U=\exp(\sqrt A)$.
The primes at most $U$ contribute at most
$e^{-\sqrt A}\sum_{k\le U}1/k=O((1+\sqrt A)e^{-\sqrt A})$ to the sum of
$e^{-A/\log p}/p$. Above $U$, the function $f(t)=e^{-A/\log t}/t$ is decreasing,
and $0\le -f'(t)\le e^{-A/\log t}/t^2$. Partial summation with Chebyshev's
upper bound $\pi(t)\ll t/\log t$ bounds this part by
\[
 O\left(\frac{e^{-H}}{\log Y}
 +\int_U^Y\frac{e^{-A/\log t}}{t\log t}\,dt\right)
 \ll e^{-H}\left(\frac1{\log Y}+\frac1H\right).
\]
The integral becomes $\int_H^{\sqrt A}e^{-s}\,ds/s$.
Thus the dominant upper bound from the large-prime range is
$O(1/h+hY/X+h e^{-H}/H)$ at these cutoffs. For the first cutoff
$H=\log h+O((\log h)^2/h)$ and this is $O(1/\log h)$.
For the second cutoff, $h e^{-H}/H=O(e^{-w(h)})$.
The conclusion remains an unconditional statement about the integer interval;
the binary-paid subset can be far smaller than the exceptional sets bounded here.
