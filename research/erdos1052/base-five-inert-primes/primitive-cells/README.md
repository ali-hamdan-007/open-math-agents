# Primitive primes in every odd-divisor cell

Let $n$ be unitary perfect, so $\prod_{p^h\parallel n}(p^h+1)=2n$. Suppose exactly two odd primes have valuation at least two, one is 5, and no odd prime congruent to 2 modulo 3 has valuation one. Write the two repeated primes as $5,b$, and put $e=v_5(n)=2^t u$ with $t\ge1$ and $u$ odd. The reciprocal branch also assumes $b\equiv2\pmod3$, $v_b(n)$ even, and $5\mid b^{v_b(n)}+1$.

Set $x=5^{2^t}$, $m_d=2^{t+1}d$ and $C_d=\Phi_{m_d}(5)$ for odd $d\mid u$. A primitive prime of $C_d$ means an odd prime $p$ with $\operatorname{ord}_p(5)=m_d$. Every cell has a primitive prime. Primitive primes from different cells are distinct even when the full cell supports overlap.

In the reciprocal branch, $5^e+1$ has at least $\tau(u)-1$ distinct odd prime divisors of valuation one in $n$, where $\tau$ counts divisors. If $b\nmid 5^e+1$, or if $\operatorname{ord}_b(5)=2^{t+1}$, the bound is $\tau(u)$. The latter bound also applies whenever $u$ is supported on 3 and 5. If $c=v_5(u)$, at least $1+c\tau(u)/(c+1)$ distinct simple primes dividing $5^e+1$ supply no factor 5 to the unitary divisor sum. The two-adic bounds are $v_2(n)\ge\tau(u)$ and $v_2(n)\ge\tau(u)+1$, respectively.

## Exact exceptional-prime calculation

For any odd $d$, the factorization $x^d+1=\prod_{k\mid d}C_k$ follows by grouping the divisors of $2^{t+1}d$ whose 2-adic valuation is $t+1$. Since $x\equiv1\pmod4$, $C_1=x+1$ has 2-adic valuation one and all other cells are odd. No cell is divisible by 5. An odd prime $p$ dividing $C_d$ also divides $x^d+1$. Its order for 5 therefore has the form $2^{t+1}s$ with $s$ odd and $s\mid d$. For any odd $k$, the same order criterion gives $p\mid x^k+1$ exactly when $s\mid k$.

Put $a=v_p(x^s+1)$. For $s\mid k$, odd-exponent lifting of the exponent gives $v_p(x^k+1)=a+v_p(k/s)$. Möbius inversion, with $d=sD$, gives
$$
v_p(C_d)=\sum_{j\mid D}\mu(D/j)\bigl(a+v_p(j)\bigr).
$$
Write $v_p(j)=\sum_{r\ge1,\,p^r\mid j}1$. The sum against $\mu(D/j)$ of the indicator $p^r\mid j$ is 1 if $D=p^r$ and 0 otherwise, by summing over divisors of $D/p^r$ whenever $p^r\mid D$. Thus
$$
v_p(C_d)=
\begin{cases}
a & d=s,\\
1 & d=sp^r,\quad r\ge1,\\
0 & \text{otherwise}.
\end{cases}
$$
If the order of 5 has a different 2-adic valuation, the prime occurs in none of the cells.

The second line is the only exceptional case. Since $s\mid p-1$, every prime dividing $s$ is smaller than $p$. So $p$ is the largest prime divisor of $d$, and there is at most one exception in a given cell. This prime has already appeared as a primitive prime at $s$. The roots-of-unity product gives $C_d\ge4^{\varphi(m_d)}$. If there is an exceptional $p$, then $p\mid m_d$, so $\varphi(m_d)\ge p-1$ and $4^{\varphi(m_d)}>p$. If there is no exception, the same product shows $C_d>1$. Hence every cell contains a primitive prime.

## Rank-two consequences

The reduction $x\equiv1\pmod3$ gives $x^k+1\equiv2\pmod3$ for all odd $k$, so $C_1\equiv2\pmod3$ and $C_d\equiv1\pmod3$ for $d>1$, by induction using the factorization. Therefore $C_1/2$ and every $C_d$ for $d>1$ are 1 modulo 3. All their odd prime factors divide $n$, and the only possible such factor 2 modulo 3 is $b$. If $b\equiv2\pmod3$, it follows that $b$ has even valuation in each cell. In particular, every exceptional prime is 1 modulo 3 under the rank-two hypotheses. If $b\equiv2\pmod3$ and $b\mid5^e+1$, then $b\nmid u$. Indeed, otherwise its primitive index $s\mid u$ is coprime to $b$ and the index $sb\mid u$ would contain $b$ to valuation one.

In the reciprocal branch, $b^{v_b(n)}\equiv-1\pmod5$ with $v_b(n)$ even forces $\operatorname{ord}_5(b)=4$, so $b\equiv\pm2\pmod5$. The base odd part $A=C_1/2$ is 3 modulo 5, a nonsquare. Its factorization therefore includes a prime $q\equiv\pm2\pmod5$ to odd valuation. This prime is different from $b$, which occurs in $A$ to even valuation, and from 5. It is a simple prime of $n$, primitive at $d=1$, with $5\nmid q+1$.

For $d>1$, a primitive prime is simple in $n$ unless it equals $b$. Only the unique primitive cell $s$ for $b$, if one exists, can lack a simple primitive prime. Also, if $3\mid d$, no primitive prime equals $b$ because all are 1 modulo 3. If $5\mid d$, all primitive primes are 1 modulo 5, so they are simple and satisfy $5\nmid q+1$. The base cell and the $c\tau(u)/(c+1)$ cells indexed by multiples of 5 therefore give the bound on simple primes supplying no 5. If every prime factor of $u$ is 3 or 5, every non-base cell falls in one of the two safe classes.

Each simple prime counted above, and each of $5,b$, contributes at least one factor 2 to $2n$. This gives the stated two-adic bounds.

If $v=v_2(n)$ is odd in the reciprocal branch, then $3\mid 2^v+1$ forces $3\mid n$. It is a simple prime outside all cells, so the count of simple odd primes of $n$ increases by one and the lower bound on $v$ increases by two, since $3+1=4$. Moreover, every odd-prime factor $p^h+1$ of the unitary divisor product is coprime to 3, by the even exponents at $5,b$ and the allowed residues of the simple primes. Hence $v_3(2^v+1)=v_3(n)=1$ and $3\nmid v$ by lifting the exponent.

The counting argument also gives a support bound without reciprocal hypotheses. Every cell has an odd primitive prime, and the cell primes together with 5 give at least $\tau(u)+1$ distinct odd prime factors of $n$.

## Replay

Run python3 check.py for exact integer checks of the valuation rule, the unique largest-prime exception, and explicit overlapping supports. These checks illustrate the cell calculation without the unitary-perfect assumptions.
