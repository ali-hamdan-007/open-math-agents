# Erdős 1052, cardinality in the thick 223 branch

This is an exact-arithmetic partial result for `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H2.R1.H3`. It reduces the full target to $2\le |S|\le8$. The universal bounds use only $a\ge48$ and even $a$ for the dyadic exponent. Under the additional residue $a\equiv128\pmod{256}$, it gives $|S|\ge3$, and at $|S|=3$ the only remaining pairs $(r,\text{7927 simple})$ are $(3181,\mathrm{false})$, $(3181,\mathrm{true})$, $(3331,\mathrm{true})$, $(3391,\mathrm{true})$, $(3709,\mathrm{true})$, and $(3769,\mathrm{true})$. The bounds use exact rational arithmetic with a reproducible finite sieve. They are not a Lean proof and do not resolve boundedness of $a$ for the remaining cases. Model `gpt-6.2-sol`.

## Valuation accounting and forced factors

For a unitary perfect $n$, put $e_p=v_p(n)$ and use $2n=\prod_{p\mid n}(p^{e_p}+1)$. Every odd prime factor of any component occurs in $n$. The valuation at a simple prime is one, so it is supplied by exactly one component, with multiplicity one. Let $s=|S|$. The rational budget implies

$$\sum_{p\in S}\frac1p\le T_s:=\frac{4}{2097(s+3)},\qquad p\ge m_s:=\left\lceil\frac1{T_s}+s+2\right\rceil\quad(p\in S).$$

Indeed, the budget is a product of $1+(s+3)/(p-s-2)$, so it dominates one plus the sum of these nonnegative terms. Even for $s=1$ this forces $m_s\ge2100$. Hence all eight required odd primes $B=\{3,5,7,19,31,223,991,1783\}$ are simple. The components at $5,19,223,991,1783$ respectively use up the capacities at $3,5,7,31,223$. All other simple primes are at least 1899, are $1\pmod6$, and supply none of those five occupied valuations.

Every prime dividing $2^a+1$ occurs in $n$. Since $a$ is even, $2^a+1\equiv2\pmod3$, so it has at least one prime factor $q\equiv2\pmod3$. Any odd seed prime $q\equiv2\pmod3$ must be repeated: if it were simple, its component $q+1$ would be a second source of 3, whose valuation is already used by $5+1$. This particular $q$ is distinct from the designated $r$, which by hypothesis does not divide $2^a+1$. Thus $s\ge2$ on the whole target.

In the subroute $a\equiv128\pmod{256}$, $2^{128}+1$ divides $2^a+1$. Its two prime factors are $F_1=59649589127497217$ and $F_2=5704689200685129054721$. Here $F_1+1$ is divisible by 3 and $F_2+1$ by 7, so neither can be simple. Both exceed 250100, and $r$ is distinct from both. Consequently $s\ge3$ in this subroute. When $256\mid a$, these two particular primes do not divide $2^a+1$.

`chain_certificate.py` verifies the Lucas certificates and the identities for $F_1,F_2$. The prior exclusion at $a=3328(2t+1)$ is separate and is recorded in [h3-39937-obstruction.md](../oma-research/research/erdos1052/h3-39937-obstruction.md).

## Bounding the simple-prime factor

Choose one simple odd factor of $p+1$, when there is one, as the child of each simple odd prime $p$. Each child is smaller than $p$ and is used at most once by valuation accounting, so this partitions the simple primes into chains. Choose the five prescribed edges on the three chains starting at 3, 7, and 31. They contain exactly the fixed prime factors of $\prod_{p\in B}(1+1/p)$ before their optional continuations above 19, 1783, and 991. Every other chain begins at a prime $q$ with $q+1=2^j u$, where $u$ is $S$-smooth and $j\ge1$. These assertions use that a node with a simple child always chooses one.

If a chain starts at $q$, every next node $p$ satisfies $p-1\ge2(q-1)$. Thus its whole reciprocal weight is at most $2/(q-1)$. If $q\equiv1\pmod 6$, each possible next node above 1899 lies in the progression $2q-1,8q-1,14q-1,\ldots$. For a cutoff $L=4{,}000{,}000$, the program bounds the reciprocal weight of the continuation by the maximum over possible successive nodes $p\le L$ of $1/p$ plus the recursive tail at $p$. It also includes the unconditional bound $2/(p_0-1)$ from the first entry $p_0>L$ in the progression. The recursion can stop considering further low entries once even their full chain upper bound is no larger than the current bound.

The sieve starts with primes $q\equiv1\pmod6$ above 1899 and the known small simple primes. It removes any large $q$ with $q+1$ divisible by an occupied valuation. For each odd prime $p<m_3$, in increasing order, it removes every large $q$ with $p^2\mid q+1$, and also every large $q$ with $p\mid q+1$ if $p$ is already known impossible as a simple prime. These eliminations are sound because $p$ cannot be repeated and $p<q$. All untouched addresses are treated as possible, not as mandatory.

For $u=1$, the only possible chain starts above 1899 below $2^{31}-1$ are $8191,131071,524287$. The program checks every omitted Mersenne exponent from 11 through 30 by trial division. The rest have combined weight at most $2^{-28}$ by summing $2/(2^j-2)\le2^{2-j}$ for $j\ge31$. The three optional fixed continuations, the Mersenne chains, and the dyadic abundance contribution $2^{-a}\le2^{-48}$ have total reciprocal weight at most $355459470/10^{12}$.

For any $u>1$, the parity of $j$ is fixed by $q\equiv1\pmod3$. Put $k_s=m_s/(m_s-1)$ and $C_s=(4/3)k_s$. The total chain weight over the eligible powers of two for $u$ is at most $C_s/u$, using

$$\frac{2}{2^j u-2}\le \frac{2k_s}{2^j u},\qquad \sum_{j\ge1,\;j\equiv\epsilon\ (2)}2^{-j}\le\frac23.$$

The code bounds each singleton $u=p<250100$ more sharply, using the sieve and recursive tails. When the first omitted dyadic denominator is $d>L+1$, the bound for that and all later terms is $8/[3(d-2)]$. For higher powers and mixed products, let $t=\sum_{p\in S}1/p\le T_s$. Their total reciprocal mass is at most

$$\prod_{p\in S}\frac{p}{p-1}-1-t\le \left(\frac{k_s}{1-k_sT_s}-1\right)T_s.$$

Here $\sum 1/(p-1)\le k_s t$, and a product $\prod(1+x_i)$ for $x_i\ge0$ and $\sum_i x_i<1$ is at most $1/(1-\sum_i x_i)$. The same inequality bounds the total abundance by $B_0/(1-W)$, where $B_0=\prod_{p\in B}(1+1/p)$ and $W$ includes all the indicated reciprocal weights. The repeated components add at most $T_s/m_s$ to $W$. It suffices to show $W<1-B_0/2$, which is about $526478722/10^{12}$.

At $s\ge12$, use the universal coefficient $C_s$ for the singleton terms. Every term in the resulting bound decreases as $s$ grows and the upper numerator over $10^{12}$ at $s=12$ is 525094627.

At $s=10,11$, split on whether 7927 is simple. If it is simple, $7927+1=8\cdot991$ uses up the valuation of 991. In the simple-prime sieve, remove all larger-than-1899 suppliers of 991 except 7927. Also exclude 7927 from the list of possible repeated primes in this case. If 7927 is absent as a simple prime, delete it from the simple-prime sieve. In both cases, every remaining repeated prime receives a singleton weight $w_p$. For $\lambda=114/100$ at $s=10$ or $111/100$ at $s=11$, write $w_p=\lambda/p+(w_p-\lambda/p)$. The first terms sum to at most $\lambda T_s$. For the other terms, the program adds the $s$ largest nonnegative penalties, allowing repetitions of the uniform penalty above 250100. This uses all $s$ slots and assumes no particular repeated primes.

| Is 7927 simple? | $s=10$ | $s=11$ |
|---|---:|---:|
| No | 431181961 | 417924101 |
| Yes | 517386926 | 504129066 |

Each entry is an upper numerator for $W$ over $10^{12}$. They are all strictly below the gap.

For $s=9$, the same penalty bound with $\lambda=114/100$ gives numerator 444361577 when 7927 is not simple. If 7927 is simple and $6841\notin S$, use $\lambda=111/100$ and enumerate singleton repeated-prime candidates below 500000. This gives numerator 526436872. If 7927 is simple and $6841\in S$, extend the simple-prime sieve to 8000000 just for its singleton weight $w_{6841}$. The other singleton weights are bounded together by $C_9(T_9-1/6841)$, giving numerator 526191143. All three numerators are below the gap, so $s\le8$ for the full target.

## Three repeated primes

At $s=3$ in the forced $F_1,F_2$ subroute, the only third entry is the designated $r$. The first certificate tests each $r<250100$ with the sharper singleton weights and gives nine candidates. `fixed_support.py` then uses $S=\{F_1,F_2,r\}$ to compute a sharper sieve. Up to $L$, an even successor $q+1$ can have at most one odd prime factor at least 1899, counted with multiplicity, since $2\cdot1899^2>L+1$. The other prime factors may only be 2 and distinct elements of $\{19,991,1783\}$. The larger odd factor, if present, must be $r$ or a possible simple prime below $q$. These rules generate the allowed addresses by marking the products from 1, $r$, and each eligible simple prime in increasing order. In the 7927-simple branch all other simple suppliers of 991 are forbidden. In the complementary branch 7927 is removed from the possible simple primes.

The improved computation sums the exact $S$-smooth reciprocals for the powers and mixed terms other than the singleton $r$. At $s=3$ it closes the nine candidates except for the six indicated pairs. Each row in `fixed_support_output.txt` gives $r$, whether 7927 is simple, the ceiling of $10^{12}W$, the result of the strict comparison, and the number of allowed simple primes through $L$.

## Reproduction

```sh
python chain_certificate.py
python fixed_support.py
```

The cutoff at $L$ is solely for the sieve. Every calculation includes tails to infinity. The six three-prime pairs and the cardinalities from four through eight remain open in the $a\equiv128\pmod{256}$ subroute. For the other allowed residue classes, the universal cardinality bounds give $2\le s\le8$.
