# Large-prime obstructions and smooth windows for Erdős 396

Let $B(n)=\binom{2n}{n}$ and $W_h(n)=\prod_{0\le i<h}(n-i)$, with $n\ge h$. A prime is paid when its valuation in $W_h(n)$ is at most its valuation in $B(n)$.

## Cofactors and the large-prime obstruction on the binary progression

If $p>2(h-1)$ and $p\mid n-i$, write $n=ap+i$. The window contains just one multiple of $p$ and its valuation is $1+v_p(a)$. Since $2i<p$, for all $j\ge1$,
$$
\left\lfloor\frac{n}{p^j}\right\rfloor=\left\lfloor\frac{a}{p^{j-1}}\right\rfloor,
\qquad
\left\lfloor\frac{2n}{p^j}\right\rfloor=\left\lfloor\frac{2a}{p^{j-1}}\right\rfloor .
$$
Thus $v_p(B(n))=v_p(B(a))$. This gives two cases.

- If $p^2>2n$, the valuation is zero. For $n>2(h-1)^2$, all primes above $\sqrt{2n}$ are paid exactly when $W_h(n)$ has no prime factor above $\sqrt{2n}$.
- If $p^2\le 2n<p^3$, the prime is paid exactly when $2(a\bmod p)\ge p$. The supply is one in that case, and the condition forces $p\nmid a$, so the demand is one.

The square-root obstruction was used for an individual offset by Pomerance, [Theorem 3](https://math.dartmouth.edu/~carlp/amm2015.pdf), and the full-window form is already recorded in [Product windows in the central binomial coefficient](https://erdosproblems.ai/wiki/research/methods/central_binomial_product_windows).

Here is a quantitative consequence on the binary progression in `carry396/progression.md`. Put $X=2^b$, $M=2^{b-u-1}$, and sample $n=2^u t-1$ in $[X/2,X)$, so $t$ runs over exactly $M$ consecutive integers. In the notation of that note, assume $\theta<\beta/2$ in addition to the conditions there. Choose any offset $0\le i<h$, which may vary with $h$. Distinct primes $p>\sqrt{2X}$ cannot both divide $n-i<X$, and all such primes are obstructions for large $h$. For odd $p\le M$ the progression hits the single requested residue on exactly $M/p+O(1)$ values of $t$, uniformly in $i$. The probability of an obstruction at this offset from a prime in $(\sqrt{2X},M]$ is therefore
$$
\sum_{\sqrt{2X}<p\le M}\frac1p+O(\pi(M)/M)
=\log\!\left(\frac{2(\beta-\theta)}{\beta}\right)+o(1).
$$
Here the error tends to zero by the prime number theorem and the limit follows from Mertens's theorem. The same probability limit holds conditional on all the local rows through the cutoff of the progression note being paid, since that event has probability $1-o(1)$. In particular, already one offset gives a constant lower bound on the obstructed fraction after the small-prime stage. The formula measures a restricted range of primes and gives no lower bound on the fraction of endpoints that pass the full window.

For comparison, on a **fixed** progression $n\equiv b_0\pmod Q$ inside $[X/2,X)$, the exact limiting obstructed fraction at any fixed offset from primes $p>\sqrt{2n}$ is $\log 2$. Count with $p>\sqrt{2X}$ by the same method, summing through $X$. The total residue-counting error divided by the progression length is $O(Q\pi(X)/X)=o(1)$. The different pointwise threshold adds at most the contribution from $\sqrt X<p\le\sqrt{2X}$, which is $o(1)$ by Mertens and the same floor bound.

## Smooth windows which also pay all primes through a logarithmic cutoff

Fix a positive integer $h$ and a real $\varepsilon>0$. There is an explicit $c=c(h,\varepsilon)>0$ and an unbounded sequence of endpoints $n$ satisfying both

1. $P^+(W_h(n))\le n^\varepsilon$.
2. Every prime $p\le c\log n$ is paid.

This adapts the exponent CRT construction of Balog and Wooley, [On strings of consecutive integers with no large prime factors](https://www.math.purdue.edu/~twooley/publ/1998%20consec.pdf), to enforce the low carry rows. Their smooth-window theorem by itself does not assert the valuation condition.

Choose pairwise coprime squarefree odd integers $d_1,\ldots,d_h$, each with $\varphi(d_j)/d_j<\varepsilon/2$. They exist by taking disjoint finite blocks from the odd primes and using the divergence of their reciprocal sum. Put $D=\prod_j d_j$. For each prime $q\le h$, use the CRT to choose an integer $e_q$ with
$$
e_q\equiv v_q(j)\pmod{d_j}\quad(1\le j\le h),\qquad
q^{e_q}>h,\qquad e_q\ge v_q(h!).
$$
For $R>h$ set
$$
M_R=\left(\prod_{q\le h}q^{e_q}\right)
    \left(\prod_{h<q\le R}q^D\right),
\qquad n=M_R-1 .
$$
All the prime-indexed products run over primes. For $q\le R$, its displayed exponent $e$ has $q^e>h$. For every $1\le j\le h$, $v_q(M_R-j)=v_q(j)$, which makes the window demand exactly $v_q(h!)$. The residue of $n$ modulo $q^s$ is $q^s-1$ for $1\le s\le e$, giving a carry at every one of these levels and paying the demand. By $\log M_R=DR+o(R)$ from the prime number theorem, $c=1/(2D)$ works for sufficiently large $R$.

For every $j$, the integer $M_R/j$ is a perfect $d_j$-th power $A_j^{d_j}$ by the exponent congruences. Hence
$$
n-(j-1)=M_R-j=j\prod_{d\mid d_j}\Phi_d(A_j).
$$
Each factor is at most $(A_j+1)^{\varphi(d)}$ in absolute value by the roots-of-unity product formula. Since $d_j$ is squarefree, $\varphi(d)\le\varphi(d_j)$ for every $d\mid d_j$. For fixed $h,d_j$ and $R\to\infty$ this bound is $M_R^{\varphi(d_j)/d_j+o(1)}\le n^\varepsilon$. The primes from $j$ are at most $h$, so all window primes obey the smoothness bound.

For $\varepsilon<1/2$, this family eliminates the square-root obstruction while also supplying all low rows at the same endpoints. Its intermediate band $c\log n<p\le n^\varepsilon$ remains uncontrolled. The high-density estimate on the binary progression cannot be applied to this sparse family without a joint estimate on smoothness and carry failures.
