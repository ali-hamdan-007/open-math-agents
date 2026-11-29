# A residue-sensitive reciprocal bound for Erdős 1052 H3

Take any instance of the exact live `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R2.H3`. Let $S$ be its repeated odd prime support and take **any** $z\in S$ with $z\ge257$. Write $U=S\setminus\{5,z\}$ and $R_i=\sum_{p\in U,\ p\equiv i\bmod3}1/p$ for $i=1,2$. Then

$$4R_1+3R_2>1.$$

In particular, if all the primes of $U$ are $2\pmod3$, then $R_2>1/3$. More generally, $R_1>1-3(R_1+R_2)$, so total reciprocal mass at most $3/10$ forces $R_1>1/10$.

## Signed denominator sum

Put $H=1/4$ and $\lambda=3/4$. Assume $R_1+\lambda R_2\le H$. Choose one of 21 regions. If the least element of $U$ is a prime $p\in[7,83]$, let $F=\{p\}$ and take $b$ to be the next prime. Otherwise $F=\varnothing$ and $b=89$, which includes $U=\varnothing$. All elements of $V=U\setminus F$ are at least $b$. There are twenty primes in $[7,83]$. Write $B=\{5\}\cup F$ and let $\chi$ be the nontrivial character modulo 3. Set

$$M=\prod_{r\in B}(1-1/r)^{-1},\qquad J=\prod_{r\in B}(1-\chi(r)/r)^{-1}.$$

Every simple odd prime is $1\pmod3$ and at least 13. Exact prime-adic balance permits at most one simple parent $s$ of any simple prime $p$ with $p\mid s+1$. Choosing one simple child of each non-leaf thus partitions the simple primes into chains terminating at leaves. A leaf denominator $d=p+1$ has positive 2-adic exponent and has all its odd prime factors in $S$. Separate $d=xh$ according to the factors in $\{2\}\cup B$ and $V\cup\{z\}$ respectively. The unsigned mass $\sum_x 1/x$ is $M$ and the signed mass $\sum_x\chi(x)/x$ equals $-J/3$, since the 2-exponent is positive. Thus for fixed $h$, the allowed residue $xh\equiv2\pmod3$ has $x$-mass $(M+\chi(h)J/3)/2$.

For the outside primes $V\cup\{z\}$ let $X_*=\prod(1-1/p)^{-1}$ and $Y_*=\prod(1-\chi(p)/p)^{-1}$. Both geometric sums converge absolutely. Removing the option $h=1$ from each, the bounding mass of denominators from $h>1$ is **exactly**

$$\frac{M(X_*-1)+(J/3)(Y_*-1)}2.$$

This sum includes composite candidates $d-1$ and therefore majorizes the actual leaf denominator mass. The coefficient of $Y_*$ is positive even if $Y_*-1$ is negative.

## Chain weights

In a simple chain the next prime is $(6j+2)p-1\ge2p-1$. Iterating, the full chain starting at $p$ has weight at most $1/p+1/(p-1)$ and hence at most $2/(p-1)$. Since $p\ge13$, its weight is at most $C_0/d$, where $C_0=(25/12)(14/13)$. For outside leaves $d\ge d_0=2\min(b,257)$, the sharper per-$1/d$ bound is $C=d_0/(d_0-1)+d_0/(d_0-2)$.

For $h=1$ the script computes an upper bound $W_0$ on the reciprocal weight of all simple chains with these leaves. Start with $C_0(M+J/3)/2$. For each smooth $d\le100000$ in the correct parity and mod-3 class, replace $C_0/d$ by zero if $d-1$ is below 13, composite, or in $B$. Otherwise replace it by the smaller of that allowance and $1/(d-1)+2/(m-1)$ for the smallest possible verified parent lower bound $m$. This lower bound is obtained by testing multipliers $2,8,14,\ldots,140$ and using 146 when none gives a prime. At $p=31$, a parent is either 61 or at least 247. After 61 the next prime is at least 487 because 121 is composite. At $p=19$, a parent is 37 or at least 151, the parent of 37 is 73 or at least 295, and the parent of 73 is at least 583 because 145 is composite. The script takes maxima over those possibilities. These computations also allow a chain to stop, since later-tail bounds are nonnegative.

## A one-dimensional convex bound

Let $t=\sum_{p\in V,\chi(p)=-1}1/p$ and $u=\sum_{p\in V,\chi(p)=1}1/p$. Subtracting the fixed weighted mass in $F$ from $H$ leaves $H'$, so $0\le t\le H'/\lambda$ and $u\le H'-\lambda t$. For $x=1/p\le1/b$, the logarithmic series gives $-\log(1-x)\le c x$ and $\log(1+x)\ge kx$ with $c=1+1/[2(b-1)]$ and $k=1-1/(2b)$. Indeed, the positive tail after $x$ in $-\log(1-x)$ is at most $x^2/[2(1-x)]$, and $\log(1+x)\ge x-x^2/2$. Define

$$A(t)=c[H'+(1-\lambda)t],\qquad D(t)=c[H'-\lambda t]-kt,\qquad Z=257/256.$$

It follows that the unsigned and signed Euler products on $V$ are at most $e^{A(t)}$ and $e^{D(t)}$ respectively. The contribution of $z$ to each product is at most $Z$ regardless of its residue. The full simple reciprocal weight is at most

$$W(t)=W_0+\frac C2\left[M(Ze^{A(t)}-1)+\frac J3(Ze^{D(t)}-1)\right].$$

For $s=(b-1)/b^2$ we have $1/p^2\le s/(p-1)$ for $p\in V$, by monotonicity. In the nonempty-subset expansion for $\prod_{V}(1+p^{-2})$ every term is at most $s$ times the corresponding term for $\prod_{V}(1+1/(p-1))$, since $0<s<1$. The former product is therefore at most $1-s+se^{A(t)}$. Using $a\ge16$ and all repeated exponents at least two, set

$$K=(1+2^{-16})(1+257^{-2})\prod_{r\in B}(1+r^{-2}).$$

The unitary abundancy is at most $G(t)=K[(1-s)e^{W(t)}+s e^{W(t)+A(t)}]$. The functions $A,D$ are affine. Both $W$ and $W+A$ are convex as sums of affine functions and positive multiples of exponentials of affine functions. As the exponential is increasing and convex, $G$ is convex, so it never exceeds the maximum of its values at $0,H'/\lambda$. This is why only two endpoints are needed for every region.

The standalone [exact checker](sieve/verify-h3-weighted-quarter-mass.py) uses exact fractions and bounds $e^x$ at each endpoint. For $0\le x<1$ it takes the degree-four Taylor sum plus $x^5/[120(1-x/6)]$. For $-1<x<0$ it takes the reciprocal of the degree-six Taylor lower bound for $e^{-x}$. The arguments and the nonnegative upper bound used for $W$ are range-checked. Its output is

```text
endpoint 0, max at all primes >= 89, abundancy <= 1999448432883/10^12
endpoint 1, max at (11,), abundancy <= 1997579323625/10^12
21 regions, 42 exact endpoint bounds below 2
```

Every region contradicts $\sigma^*(n)/n=2$. This proves the claimed inequality. The argument does not give a uniform upper bound on $a$.
