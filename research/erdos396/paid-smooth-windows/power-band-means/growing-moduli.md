# Power-band means on growing progressions

Use the notation of [the fixed-progression argument](argument.md). First keep the width $h$ fixed, and allow both $Q=Q(X)$ and the prescribed residue $b=b(X)$ to vary. All conclusions below concern the mean number of unpaid primes dividing one offset.

## Subpower moduli

If $\log Q=o(\log X)$, all fixed-band limits and the full limiting mean remain valid, uniformly in the prescribed residue. More precisely the proof works uniformly for every $1\le Q\le X^{\epsilon(X)}$ with any prescribed $\epsilon(X)\to0$. The progression has $T=X/(2Q)+O(1)=X^{1-o(1)}$ endpoints. In the interior of a fixed band, its primes are eventually larger than $Q$, and the relative error in the residue count is $O(p^m/T)=o(1)$. The fixed-band edge error may no longer be bounded by $\pi(X)/T$. Instead, bound divisibility on the edges up to $p\le T$ using the residue estimate and $\pi(T)/T=o(1)$. For primes above $T$, reverse the order of counting.

For the top edge $p>T$, write $n-i=kp$ so $1\le k<X/T$. Put $d=\gcd(b-i,Q)$ and $q=Q/d$. Since $p\nmid Q$, necessarily $\gcd(k,Q)=d$. Thus $k=dj$ with $\gcd(j,q)=1$ and $j<X/(dT)\le 3q$ eventually. For each such $j$, the congruence $jp\equiv (b-i)/d\pmod q$ specifies a reduced residue class. Brun–Titchmarsh through $X/(dj)$ bounds its number of primes by
$$
\ll \frac{X}{dj\varphi(q)\log X},
$$
since $\log(X/(dj q))=(1-o(1))\log X$ uniformly. For $q=1$ use the prime number theorem upper bound, which gives the same estimate. The resulting bound after dividing by $T$ is
$$
\ll \frac1{\log X}\frac{q}{\varphi(q)}
\sum_{\substack{j\le 3q\\(j,q)=1}}\frac1j
\le \frac1{\log X}\prod_{\ell\le3q}\left(1-\frac1\ell\right)^{-1}
\ll \frac{\log(3q)}{\log X}=o(1).
$$
Here the sum is bounded by the Euler product over primes $\ell\le3q$ not dividing $q$, and $q/\varphi(q)$ supplies the other factors. The last bound is Mertens's product theorem. This completes edge control, including the top band.

For the uniform lower tail, first consider $p\nmid Q$ above $Z>\max(2,2(h-1))$. Use $r=\lfloor\log_p T\rfloor$ in the digit estimate, so that a union of residues modulo $p^r$ has at most twice its uniform probability. The reciprocal-prime masses of the new bands indexed by $r$ are bounded uniformly by Mertens as before. If $p\le X^{1/(M+1)}$, then $r\ge(M+1)/2-1$ for sufficiently large $X$, giving a geometric bound. The squares cost $O(Z^{-1}+\sqrt X/T)$, since the square events have $p\le\sqrt X$.

The exceptional primes are those dividing $Q$ and the primes at most $Z$. Let $a=v_p(Q)$ and $r=\lfloor\log_p T\rfloor$ for each. Uniformly on the exceptional set, $r\to\infty$ and $a=o(r)$: for $p\mid Q$, use $a\log p\le\log Q=o(\log T)$ and $\log p\le\log Q$, while the primes at most $Z$ are bounded. Among the bottom $r$ digits of $n$ the first $a$ are prescribed, and the uniform-progression probability on any set of possible extensions is at most twice the independent-uniform probability, because $p^{r-a}\le T$. Set $J=\lfloor r/(20h)\rfloor$. Outside a prime-power event of probability at most $h(p^{a-J}+1/T)$, none of the window terms is divisible by $p^J$. Then the demand is at most $h(J-1)\le r/20$. Each random digit at least $\lceil p/2\rceil$ independently forces a carry and has probability at least $1/3$; there are $r-a\ge r/2$ such random digits. The binomial lower-tail bound thus gives unpaid probability $O_h(e^{-c_h r})$, absorbing the prime-power error since $J-a\gg_h r$.

For each digit band $r=k$, each prime divisor of $Q$ therein has $\log p>\log T/(k+1)$, so there are at most $(k+1)\log Q/\log T$ such divisors. Summing $O_h(e^{-c_h k})$ against this bound gives $o(1)$ uniformly. The finitely many primes at most $Z$ also contribute $o(1)$. Letting $Z\to\infty$ leaves the required geometric lower-tail bound. Thus the limiting mean holds for all prescribed residues of a subpower modulus.

## Power-size binary moduli

Suppose $Q=2^u=X^{\alpha+o(1)}$ for a fixed $0<\alpha<1$, so $T=X^{1-\alpha+o(1)}$. For fixed exponents
$$
\frac1{m+1}<a<b<\min\left(\frac1m,\frac{1-\alpha}{m}\right),
$$
the mean on $X^a<p\le X^b$ tends to $2^{1-m}\log(b/a)$. There are exactly $m$ possible doubling carry levels, $p^m/T=o(1)$, and $p\nmid Q$. The aggregate square-divisor upper bound is $O(X^{-a}+X^b/T)=o(1)$. This directly accessible interval is nonempty precisely when $\alpha<1/(m+1)$. It gives a lower bound of
$$
2^{1-m}\max\left(0,\log\frac{(1-\alpha)(m+1)}m\right)
$$
for the liminf over the entire $m$th band.

For the lower tail of odd primes put $r=\lfloor\log_p T\rfloor$. For $p>\max(2,2(h-1))$, the same residue bound gives $2p^{-1}(2/3)^{r-1}$ away from square events. In the range $p\le X^{1/(M+1)}$, the minimum $r$ is $\ge\tfrac12(1-\alpha)(M+1)-1$ for all sufficiently large $X$. Mertens bounds the prime reciprocal mass in each band indexed by $r$, this time using $T$ in place of $X$. The square event contribution for $Z<p\le X^{1/(M+1)}$ is $O(Z^{-1}+X^{1/(M+1)}/T)$. This tends to $O(Z^{-1})$ when $M$ is sufficiently large in terms of $\alpha$. Fixed odd primes still have vanishing unpaid probability by the fixed-prime argument with $p^s\le\sqrt T$. The binary row is paid for $b=-1$ and fixed $h$ once $2^u>h$ and $u\ge v_2(h!)$, because the demand equals $v_2(h!)$ and the bottom $u$ ones produce $u$ carries. More generally, for a fixed width and a prescribed residue with no window term zero modulo $2^u$, the binary demand is determined by the bottom $u$ bits, and it suffices that these bits supply that demand. Even without this deterministic condition, the result holds if the probability of a binary deficit tends to zero. These facts give a geometric lower-tail bound with rate depending on $\alpha$. They do not settle the full fixed-band coefficients at power-size moduli.

For the dyadic progression in the prior low-row note, $X=2^{\lceil\beta h\rceil}$ and $Q=2^{\lceil\theta h\rceil}$, so $\alpha=\theta/\beta$. The interior interval result still holds for every chosen offset $0\le i<h$ because $h=O(\log X)$ and the counted primes exceed $2(h-1)$. The odd tail estimate for primes above $2h$ is unchanged, with the square-event sum starting at $2h$. Primes below $2h$ have total expected unpaid count $o(1)$ by the per-prime summation in the low-row proof. The same note gives $\Pr(2\text{ unpaid})=o(1)$ when $2^u>h$ and $\beta+\theta>2$. It is enough more generally for this application to assume directly that the binary-row unpaid probability tends to zero.

When $\alpha<1/2$, the reverse cofactor count above still gives an upper bound $O(\alpha/(1-2\alpha))$ in the limit for the mean contribution from $p>T$, by replacing the logarithmic denominator by $(1-2\alpha+o(1))\log X$. It gives no exact asymptotic there. Joint payability at all offsets remains outside this argument. Smooth endpoint families have a different sampling law.

[Lenstra and Pomerance, Brun–Titchmarsh inequality, Lemma 11.1](https://pure.mpg.de/rest/items/item_3185527_3/component/file_3451085/content)
