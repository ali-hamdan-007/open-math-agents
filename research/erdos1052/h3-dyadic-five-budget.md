# Simple prime factors contribute at least 2,457 to the dyadic valuation

Let $n$ satisfy the hypotheses of the Erdős 1052 reduction
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R2.H3`.
Let $a=v_2(n)$, let $P$ be the odd prime divisors of exponent one,
and let $S$ be the odd prime divisors of exponent at least two. Then

$$
T=\sum_{q\in P}v_2(q+1)\ge2457,\qquad a+1\ge2457+|S|.
$$

With the independently established $|S|\ge26$, it follows that
**$a\ge2488$**. The estimate on $T$ holds independently of $|S|$.

## Unitary abundance

Unitary perfection gives $\sigma^*(n)/n=\prod_{p^e\parallel n}(1+p^{-e})=2$.
The hypotheses give $a\ge488$, $3\nmid n$, and $v_7(n)\ne1$.
Every simple odd prime is one modulo three. Consequently every $q\in P$
is at least 13 and is one modulo six. Also $5\in S$, and $e_5=v_5(n)$
is even because 5 is two modulo three.

For $X=100000$, put

$$
B=(1+2^{-488})\frac{X+1}{X}
  \prod_{\substack{5\le p\le X\\p\ \mathrm{prime}}}(1+p^{-2}),
\qquad
h(q)=\frac{1+q^{-1}}{1+q^{-2}}=\frac{q(q+1)}{q^2+1}.
$$

The dyadic component is at most $1+2^{-488}$, and each repeated odd
prime contributes at most $1+p^{-2}$. For primes above $X$, the
product of these baseline factors is bounded by the larger product of
$(1-j^{-2})^{-1}$ over all integers $j>X$. Its partial product through
$M$ equals $M(X+1)/(X(M+1))$, so its limit is $(X+1)/X$.
It follows that $\sigma^*(n)/n\le B\prod_{q\in P}h(q)$.

## The two exponent cases

Assume $T\le2456$. Write $m=45000$, $F=(m+1)/m$, $G=201/200$,
$c(q)=v_2(q+1)$ and $d(q)=v_5(q+1)$. In the following products,
$\mathcal Q$ consists of all primes $13\le q<m$ congruent to one modulo
six. Every $q\in P$ has $c(q)\ge1$. When $q\ge m$,
$h(q)<1+1/q\le F$, so $h(q)F^{-c(q)}\le1$.
Dividing this quantity by $G^{d(q)}$ can only decrease it. Thus all
positive corrections above one are captured by the finite set $\mathcal Q$.

If $e_5\le4$, the simple components $q+1$ of $\sigma^*(n)$ give
$\sum_{q\in P}d(q)\le v_5(\sigma^*(n))=v_5(2n)=e_5\le4$.
Extracting the two corresponding powers from the simple-prime product gives

$$
\frac{\sigma^*(n)}n\le B F^{2456}G^4
\prod_{q\in\mathcal Q}\max\{1,h(q)F^{-c(q)}G^{-d(q)}\}.
$$

If $e_5\ge6$, the baseline already includes $1+5^{-2}$ at 5, whereas
the actual contribution is at most $1+5^{-6}$. In this case,

$$
\frac{\sigma^*(n)}n\le B F^{2456}\frac{1+5^{-6}}{1+5^{-2}}
\prod_{q\in\mathcal Q}\max\{1,h(q)F^{-c(q)}\}.
$$

The even exponent $e_5$ lies in one of the two cases. Both bounds are
strictly below two, as the following exact comparisons show.

| Condition | Factors above one in the finite product | Upper bound rounded upwards |
| --- | ---: | ---: |
| $e_5\le4$ | 1,251 | 1.948772721828 |
| $e_5\ge6$ | 1,651 | 1.999975800593 |

This contradicts unitary perfection. Hence $T\ge2457$.

## Dyadic valuation

The component $2^a+1$ is odd, and $p^{v_p(n)}+1$ is even for each
$p\in S$. Thus

$$
a+1=v_2(\sigma^*(n))=T+\sum_{p\in S}v_2(p^{v_p(n)}+1)\ge T+|S|.
$$

If $|S|\ge26$, this gives $a\ge2457+26-1=2482$.
The H3 hypothesis $8\mid a$ raises the bound to $a\ge2488$.

## Reproducing the finite comparisons

Run both commands from the `sieve` directory with standard-library Python 3.

```sh
python verify-h3-dyadic-five-budget.py
python audit-h3-dyadic-five-budget.py
```

The first checker enumerates primes by a sieve. When multiplying by a
positive ratio $u/v$, it replaces the integer register $H$ by
$\lceil Hu/v\rceil$, so $H/2^{96}$ stays an upper bound. It selects
factors above one by exact integer comparison. The independent checker
enumerates primes by trial division and forms complete numerators and
denominators with a product tree. It tests each final numerator against
twice its denominator before rounding for display. Both obtain the two
ceilings above and a common baseline ceiling $B\le1.094278848141$.

