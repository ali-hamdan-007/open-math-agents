# Truncating a closed prime support at $2^{96}$

Let $S$ be a finite set of primes greater than 3. Suppose $S$ contains every prime factor greater than 3 of $p+1$ for each $p\in S$, that each such factor occurs at most once in the product of all $p+1$, and that $\sum_{p\in S}v_3(p+1)\le4$. Set $M=2^{96}$, $S_0=\{p\in S:p<M\}$, and $T=S\setminus S_0$. Write $P(A)=\prod_{p\in A}(1+1/p)$.

Choose one child $c\ge5$ dividing $p+1$ for each $p$ with at least one such divisor. Uniqueness of incoming payments makes these chosen edges disjoint directed paths, including isolated primes. The bottom $b$ of a path has no child, so $b+1=2^e3^f$ for $e\ge1$ and $f\ge0$. Going upward along any edge from $u$ to $v$, we have $v\ge2u-1$. Therefore the intersection of a path with $T$ is an upward terminal segment. If its first prime is $m\ge M$, its abundance is at most $(m+1)/(m-1)$, by reverse induction using
$$
\left(1+\frac1u\right)\frac{v+1}{v-1}\le\frac{u+1}{u-1}.
$$
In particular its reciprocal abundance is at least $1-2/(m+1)$.

Since $\prod_i(1-z_i)\ge 1-\sum_i z_i$ for $0\le z_i\le1$, the quantity $1-P(T)^{-1}$ is at most the sum of $2/(m+1)$ over the nonempty path segments. Bound that sum in three groups.

- There are at most four paths whose bottom has $f>0$, since each such bottom costs at least one unit of $v_3$. Each segment contributes less than $2/M$.
- If a path has $f=0$ and its bottom is less than $M$, its bottom is $2^e-1$ with $e\le96$. These give at most 96 paths, each contributing less than $2/M$.
- If a path has $f=0$ and its bottom is at least $M$, then the first prime of the segment is the bottom $m=2^e-1$. Here $e\ge97$ and $e$ is odd because $e$ must be prime. The exponents are distinct, so the sum of contributions in this group is at most $\sum_{j\ge0}2/2^{97+2j}=4/(3M)$.

Consequently
$$
0\le 1-P(T)^{-1}\le\frac{200+4/3}{M}<2^{-88}.
$$
If $P(S)\le R=243/128<2$, then
$$
0\le P(S)-P(S_0)=P(S)(1-P(T)^{-1})<2^{-87}.
$$
The truncated set $S_0$ still satisfies closure because a child is always smaller than its parent. Its payment uniqueness and ternary budget are inherited.

For the H1 split-seed setting, deleting the two stipulated roots leaves a support $S$ as above with $0<R-P(S)<2^{-511}$. Thus $R-P(S_0)<2^{-511}+2^{-87}<2^{-86}<2^{-79}$. A certificate excluding the width-79 open interval for truncated supports therefore implies H1.
