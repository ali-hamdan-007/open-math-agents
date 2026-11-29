# Simultaneous local divisibility on a binary progression

Fix $\beta>1+\tfrac12\log_2 3$. Choose $\theta$ satisfying
\[
  \max(0,2-\beta)<\theta<\beta-\log_2 3.
\]
This interval is nonempty. For integer $h\to\infty$ put $b=\lceil\beta h\rceil$,
$u=\lceil\theta h\rceil$, $X=2^b$, and $M=2^{b-u-1}$. Sample $n$ uniformly
among integers in $[X/2,X)$ of the form $2^u t-1$. There are exactly $M$ choices.
Let $A=(\log M)\log2$, using natural logarithms except where base 2 is explicit.

**Conclusion.** With probability tending to one, every prime
\[
 p\le Y=\exp(A/\log h)
\]
satisfies $v_p(n(n-1)\cdots(n-h+1))\le v_p\binom{2n}{n}$. In particular, for
each sufficiently large $h$ there is an endpoint in the stated range satisfying
all these inequalities at once. The exceptional probability is $O(1/\log h)$.
The conclusion extends to $Y=\exp(A/(\log h-\log\log h+w(h)))$ for any
$w(h)\to\infty$ with $w(h)=o(\log h)$. This is a sufficient cutoff; the proof
does not establish an optimal cutoff.

**Binary row.** The integer $t-1$ is uniform in $[M,2M)$, and $n$ has its bottom
$u$ bits equal to one with $t-1$ above them. For large $h$ we have $2^u>h$.
For every $0\le i<h$, $n-i\equiv-(i+1)\pmod{2^u}$ and
$v_2(i+1)<u$, giving demand exactly $v_2(h!)\le h$.
Kummer's theorem makes the supply the number of ones in $n$, distributed as
$u+1+\operatorname{Bin}(b-u-1,1/2)$. Its mean $(b+u+1)/2$ exceeds $h$ by a
fixed positive multiple of $h$ since $\beta+\theta>2$. The binary failure
probability is $O(e^{-ch})$ by a binomial tail bound.

**Odd rows through $h^2$.** For each odd prime $p$ put
$L=\lfloor\log_p M\rfloor$. Multiplication by $2^u$ is invertible modulo
$p^L$, so each bottom digit string occurs at most $M/p^L+1$ times as $t$ runs
over its interval. The probability of every event on these $L$ digits is at most
twice its probability under independent uniform digits.

Uniformly in $3\le p\le h^2$ there is a fixed $\eta>0$ such that
\[
 v_p(h!)\le (1/2-3\eta)L
\]
for sufficiently large $h$. Indeed, $v_p(h!)\le h/(p-1)$ and
$\log p/(p-1)\le(\log3)/2$. Also $\log M/h\to(\beta-\theta)\log 2>\log 3$
and $L\gg h/\log h$. The integer floor in $L$ therefore introduces a relative
error tending to zero uniformly.

Write $V=\max_{0\le i<h}v_p(n-i)$. Summing the counts of multiples of $p^j$
among the $h$ consecutive integers gives demand at most $v_p(h!)+V$, as each
level $j\le V$ contributes at most $\lfloor h/p^j\rfloor+1$. With
$r=\lceil\eta L\rceil$ counting progression residues gives
\[
 \Pr(V\ge\eta L)\le h(p^{-r}+M^{-1}).
\]
Here the bound follows by a union over offsets, without any requirement that
their residue classes be different. Since $p^r\ge(M/p)^\eta$, this bound is
$O(e^{-c h})$ uniformly in the band.

Under uniform independent bottom digits, the carry count $Z$ from doubling
those $L$ digits has mean $L/2+O(1)$ uniformly for all odd $p$. Revealing the
digits successively gives Doob increments bounded by $p/(p-1)\le3/2$, since
the expected effect of a changed carry shrinks by $1/p$ at each successive
digit. More explicitly, its one-step transition mean given carry $x$ is
$(p-1)/(2p)+x/p$. Azuma's inequality thus gives
$\Pr(Z<(1/2-\eta)L)=O(e^{-cL})$, and comparison to the progression costs at
most a factor two. The full supply contains these carries and can only be larger.
On the joint good event it exceeds the demand. Summing failure probabilities
through $h^2$ gives $O(h^2e^{-c' h/\log h})$.

**Odd rows above $h^2$.** The chance of any $p^2\mid n-i$ for
$h^2<p\le Y$ and $i<h$ is at most
\[
 h\sum_{h^2<p\le Y}(p^{-2}+M^{-1})=O(h^{-1}+hY/M),
\]
by invertibility modulo each $p^2$. On the complementary event the demand at
each such $p$ is at most one. Failure requires $n\bmod p<h$ and no doubling
carry. The bottom digit of $n$ has at most $h$ possible values and every higher
one among the bottom $L$ digits is at most $(p-1)/2$. Hence the probability of
this latter event is bounded by
\[
  \frac{2h}{p}\left(\frac{p+1}{2p}\right)^{L-1}
  \ll \frac hp\,\exp(-A/\log p).
\]
The implied constant is absolute for sufficiently large $h$, because
$(1+1/p)^L\le\exp(L/p)$ and $p>h^2$. Both claimed cutoffs have $2\le L$ for
large $h$.

To sum, let $H=A/\log Y$ and $U=\exp(\sqrt A)$. Terms up to $U$ contribute
$O(h(1+\sqrt A)e^{-\sqrt A})$. Above $U$ the weight
$f(t)=e^{-A/\log t}/t$ is decreasing with $-f'(t)\le e^{-A/\log t}/t^2$.
Partial summation using $\pi(t)\ll t/\log t$ gives
\[
 \sum_{U<p\le Y}h f(p)
 \ll h\left(\frac{e^{-H}}{\log Y}+
       \int_H^{\sqrt A}\frac{e^{-s}}s\,ds\right)
 \ll he^{-H}\left(\frac1{\log Y}+\frac1H\right).
\]
At the first cutoff $H=\log h$; at the second
$H=\log h-\log\log h+w(h)$. Together with $Y=M^{o(1)}$, these estimates
give the two assertions by a union bound over all rows, including the binary row.

**Relation to the inspected R5 brief.** R5 uses endpoints of the form
$(B!)^{(k+1)^2}(t+1)-1$ and requires sufficiently many endpoints satisfying
every large-prime condition $p>Y$ to survive additional sieve losses. The
present progression gives an unconditional density statement for primes
through the displayed growing cutoff. Prime divisors of the window exceeding
$Y$ can still obstruct divisibility. No estimate here controls those divisors
or proves Erdős 396.
