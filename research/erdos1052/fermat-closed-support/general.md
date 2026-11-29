# Bounds for even binary exponents

Let $a>0$ be even, $F=2^a+1$, and let $Q$ be any finite set of primes greater than 3 satisfying
$$
256F\prod_{p\in Q}(p+1)=2^{a+1}243\prod_{p\in Q}p.
$$
The width-80 exact abundance certificate excludes the open interval $(R-2^{-80},R)$, where $R=243/128$, for supports closed under all prime divisors greater than 3 of $q+1$, with no repeated incoming odd-prime payment and total $3$-valuation cost at most four.

Valuation at a prime $p>3$ gives
$$
v_p(F)+\sum_{q\in Q}v_p(q+1)=\mathbf 1_{p\in Q}.
$$
Thus the prime divisors of $F$ belong to $Q$. A prime of $Q$ is either such a seed or has a unique parent $q\in Q$ with $p\mid q+1$. Each parent is strictly larger since $q+1$ is an even multiple of $p$. Following parents reaches a seed, so every $p\in Q$ is at most $F$. Valuation at 3 gives total cost exactly five since $F\equiv2\pmod3$.

## Removing the upward chain

Take any $q\in Q$ with $q\equiv2\pmod3$. Remove $q$ and its entire upward parent chain. Every removed prime has no parent or has its parent removed, so no retained prime is a parent of a removed prime. The retained support is closed, preserves uniqueness of all odd-prime payments, and has cost at most four because $3\mid q+1$.

Let $C$ denote the abundance of the removed chain. For a parent $y$ of $x$ we have $y\ge2x-1$. Hence $C\le(q+1)/(q-1)$ by reverse induction, using
$$
\left(1+\frac1x\right)\frac{y+1}{y-1}\le\frac{x+1}{x-1}.
$$
The abundance of the retained support is $R(1-1/F)/C<R$, so its deficit from $R$ is at least $2^{-80}$. Since $1-1/C\le 2/(q+1)$ and $F\ge q$, the deficit is at most
$$
R\left(\frac1F+\left(1-\frac1F\right)\frac2{q+1}\right)<\frac{3R}{q}.
$$
Thus every prime $q\equiv2\pmod3$ in $Q$ satisfies $q<3R\,2^{80}<2^{83}$.

## A sharper bound for seed primes

Some prime $r\mid F$ satisfies $r\equiv2\pmod3$, since $F\equiv2\pmod3$. The following applies to every such seed. Its removed chain is a singleton, and the deficit is
$$
R\left(\frac1F+\left(1-\frac1F\right)\frac1{r+1}\right)
=\frac{R}{r+1}\left(1+\frac rF\right)\le\frac{2R}{r+1}.
$$
It follows that $r+1\le 2R\,2^{80}=243\cdot2^{74}<2^{82}$.

Write $t=v_2(a)$ and $d=\operatorname{ord}_r(2)$. Because $2^a\equiv-1\pmod r$, we have $d\mid 2a$ and $d\nmid a$, hence $v_2(d)=t+1$. This shows $2^{t+1}\mid r-1$ and $t\le80$. If $t\ge2$, then $r\equiv1\pmod8$, so 2 is a quadratic residue modulo $r$ and $d\mid(r-1)/2$. Thus $2^{t+2}\mid r-1$, giving $t\le79$.

## Finite refinement to $v_2(a)\le70$

Put $A=R2^{80}=243\cdot2^{73}$. For $t\ge8$, $F\ge2^{256}+1>A(A+1)$. The exact seed deficit multiplied by $2^{80}$ is
$$
\frac A F + \left(1-\frac1F\right)\frac A{r+1}.
$$
If $r+1\ge A+1$, this is bounded by $A/F+A/(A+1)<1$, contrary to the certificate. Hence $r+1\le A$.

For $71\le t\le79$ write $r=k2^{t+2}+1$, so $1\le k\le(A-2)/2^{t+2}$, and impose $r\equiv2\pmod3$. Let $k_{\rm odd}$ be the odd part of $k$. The odd part of $d$ divides $k_{\rm odd}$, and $v_2(d)=t+1$, so necessarily
$$
2^{2^t k_{\rm odd}}\equiv-1\pmod r.
$$
Exact modular exponentiation leaves only the following four integers.

| $t$ | $k$ | $r$ | Contradiction |
|---|---:|---:|---|
| 73 | 5 | 188894659314785808547841 | $7^2\mid r+1$. |
| 73 | 29 | 1095589024025757689577473 | Both $13$ and $36353$ divide $r+1$. Since $83\mid36353+1$, both $13+1$ and $83+1$ pay 7. |
| 72 | 67 | 1265594217409064917270529 | $587\mid r+1$ and $7^2\mid587+1$. |
| 72 | 85 | 1605604604175679372656641 | $19,53\mid r+1$ and $5\mid19+1$. The distinct sources $r,53,5$ pay at least $2+3+1$ units of 3. |

The companion script checks the displayed modular filters, the primality of all small successor primes by trial division, and each valuation contradiction.
