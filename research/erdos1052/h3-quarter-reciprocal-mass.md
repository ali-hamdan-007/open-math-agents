# A uniform reciprocal-mass bound in the live H3 branch

Let $n$ satisfy the full hypotheses of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R2.H3`. Write $a=v_2(n)$, let $S$ be its repeated odd prime support, and take any $z\in S$ with $z\ge257$. Write $U=S\setminus\{5,z\}$. Then

$$\sum_{w\in U}\frac1w>\frac14.$$

This statement holds uniformly over the cardinality of $S$. It strengthens the earlier lower bound $1/6$ and leaves the upper bound on $a$ open.

Suppose instead the sum is at most $H=1/4$. Fix a subset $F$ of $U$ and a prime lower bound $b$ for every prime in $V=U\setminus F$. Put $R=\{5\}\cup F$. Every prime in $U$ is at least 7. For $V$ write $D_V=\prod_{w\in V}(1-1/w)^{-1}$. The log series gives

$$-\log(1-x)\le x+\frac{x^2}{2(1-x)},\quad 0\le x<1.$$

Applying this with $x=1/w$ yields

$$\log D_V\le L:=\left(1+\frac1{2(b-1)}\right)\left(H-\sum_{w\in F}\frac1w\right).$$

In each region below $0\le L<1$. Let $E(t)=\sum_{j=0}^4 t^j/j!+t^5/[120(1-t/6)]$, which dominates $e^t$ for $0\le t<1$ by a geometric bound on the Taylor tail. Put $D=E(L)$.

Use the [audited simple-chain bound](h3-simple-chain-cardinality.md) for leaves whose denominators $p+1$ use only 2 and primes in $R$. Let $W_R$ be its exact rational output `fixed_prime_weight(F)[0]` after making the following two refinements. A chain uses at most one larger simple parent of a given prime. For a prime $r$ the possible parent is $(6j+2)r-1$ with $j\ge0$. If a chain omits the parent $2r-1$, all remaining choices have parent at least $8r-1$. A tail starting at any prime of size at least $m$ contributes at most $2/(m-1)$, by the geometric growth of the chain. This also bounds an empty tail.

- At leaf 31, the branch through 61 contributes at most $1/61+2/486$ above 31. The number $121=2\cdot61-1$ is composite, so after 61 any parent is at least $8\cdot61-1=487$. A chain omitting 61 has tail at most $2/246$, since its first parent is at least $8\cdot31-1=247$. Replace the old allowance $1/31+2/60$ by $1/31+\max(1/61+2/486,2/246)$.
- At leaf 19, the first parent is either 37 or at least 151. In the first case the next is either 73 or at least 295. Following 73, the number $145=2\cdot73-1$ is composite, so a later parent is at least 583. Replace the old allowance $1/19+2/36$ by $1/19+\max(2/150,1/37+\max(2/294,1/73+2/582))$.

The denominators 20 and 32 are distinct and lie in the base semigroup because 2 and 5 are present. Both are below the code's finite cutoff. Their old allowances are the ones shown, since their least possible parents are 37 and 61, and those allowances are each below the original generic estimate $(25\cdot14)/(12\cdot13\cdot d)$ at the corresponding denominator $d$. If the leaf belongs to $R$, the original computation has already removed its whole allowance and the refinement skips it. Otherwise the difference between its old and refined allowance is subtracted exactly once. Even if two other potential leaf chains intersect, each separate allowance still majorizes its entire chain, so summing them gives an upper bound. Thus the revised $W_R$ bounds the sum of reciprocal chain weights from all these leaves. Every remaining leaf denominator has positive exponent at 2 and at least one prime factor in $V\cup\{z\}$. It is consequently at least $d_0=2\min(b,257)$. For a chain beginning at a leaf of denominator $d$, the total reciprocal weight is at most $1/(d-1)+1/(d-2)$. Hence its weight per $1/d$ is at most $C=d_0/(d_0-1)+d_0/(d_0-2)$, since both summands decrease with $d_0$.

Define $M=\prod_{r\in R}r/(r-1)$, $J=\prod_{r\in R}r/(r-\chi(r))$ with $\chi(r)=1$ at $r\equiv1\pmod3$ and $-1$ at $r\equiv2\pmod3$. For each fixed outside factor $h$ supported on $V\cup\{z\}$, the sum of reciprocals of the remaining parts $d/h$ with $d\equiv2\pmod3$ is at most $(M+J/3)/2$. Indeed, over positive 2-exponent the unsigned sum is 1 and the signed sum is $-1/3$. The two parity classes have masses $(M\pm J/3)/2$. Summing over the nontrivial outside factors $h>1$ multiplies this bound by

$$\frac z{z-1}D_V-1\le\frac{257}{256}D-1.$$

Thus all simple-prime reciprocal mass is bounded by

$$W=W_R+C\frac{M+J/3}{2}\left(\frac{257}{256}D-1\right).$$

The simple-prime abundance contribution is at most $e^W$. To bound the repeated primes in $V$, put $c=(b-1)/b^2$. For each $w\ge b$, $1/w^2\le c/(w-1)$ by monotonicity. Comparing the nonempty-subset expansions of the two products, and using $0<c<1$, gives

$$\prod_{w\in V}(1+w^{-2})\le1+c(D_V-1)\le1+c(D-1).$$

Since $a\ge488$ and all repeated exponents are at least two, the remaining abundance is at most

$$K=(1+2^{-16})(1+257^{-2})\prod_{r\in R}(1+r^{-2})\left(1+c(D-1)\right).$$

For each prime $p$ from 7 through 83, take the region with $\min U=p$, set $F=\{p\}$, and use the next prime after $p$ as $b$. The last region allows all $U$ whose every element is at least 89, including the empty set, with $F=\varnothing$ and $b=89$. These 21 regions exhaust all $U$. The companion [quarter-mass checker](sieve/verify-h3-quarter-mass.py) uses rational arithmetic throughout, checks $0\le W<1$, and verifies

```
21 regions; max at all primes at least 89; abundancy <= 1999448432883/10^12 < 2
```

The resulting bound $\sigma^*(n)/n\le KE(W)<2$ contradicts unitary perfection.
