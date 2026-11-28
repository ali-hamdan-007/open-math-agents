# An obstruction to a uniform simple-chain bound for Erdős 1052 H3

Consider the exact target `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R2.H3` whose hypotheses include `5 ∈ S`, `3 ∤ n`, and `n.factorization 7 ≠ 1`. Write $\sigma^*(n)=\prod_{p^e\parallel n}(1+p^e)$.

**Theorem.** For an unbounded sequence of $a$, there are integers $n$ with $v_2(n)=a$ satisfying every displayed H3 antecedent other than unitary perfection. Furthermore,

1. $\sigma^*(n)>2n$;
2. $v_p(\sigma^*(n))=v_p(2n)$ for every prime $p\mid n$ except one repeated odd prime $u$;
3. $v_u(\sigma^*(n))=1<v_u(n)$, and $u$ can exceed any prescribed bound;
4. every prime divisor of $p+1$ belongs to the support of $n$ whenever $p$ is a simple odd prime of $n$.

In particular, a cardinality-independent upper bound strictly below two for the simple-chain abundance relaxation is impossible. The construction also admits a deficient variant, proved below. The theorem leaves open arguments using the exact balances at all repeated primes or the requirement that all prime factors of repeated successors belong to the support.

## One finite input

The companion [integer sieve](sieve/verify-h3-abundant-simple-support.py) constructs a finite set $P$ of primes $p\ge13$, all $1\pmod3$, with

$$\prod_{p\in P}(1+1/p)>2,\qquad T-|P|\ \text{odd},\qquad T=\sum_{p\in P}v_2(p+1).$$

For each $s\in P$, $b_s=\sum_{p\in P}v_s(p+1)$ is zero or one. To check this, the program separately visits all possible parents $p=(6j+2)s-1$ of each selected $s$ and checks that there is at most one selected parent and that $s^2\nmid p+1$. This parametrization is exhaustive because both primes are $1\pmod3$ and the multiplier is even. All parents exceed the child. The sieve of Eratosthenes certifies the primalities. At each selected prime the integer register $H$ is replaced by $\lfloor H(p+1)/p\rfloor$, starting from $2^{60}$, so its final ratio to $2^{60}$ is a lower bound for the product.

The exact output is

```
count=196651 last=11275609 dyadic_cost=384682
product_lower_bound=2305843110707114378/1152921504606846976 > 2
cost_minus_count_odd=True
```

## The seed and the original support

Let $R_0$ consist of 5 together with all odd prime divisors of $\prod_{p\in P}(p+1)$ that lie outside $P$. In particular $3\notin R_0$. Choose any sufficiently large multiple $a$ of 128 and all $s-1$ for $s\in P\cup R_0$. Every such $s$ is absent from $2^a+1$.

Since $2^a+1\equiv2\pmod3$, choose a prime $z\equiv2\pmod3$ with $v_z(2^a+1)$ odd. To check the seed restrictions, set $h=v_2(a)\ge7$. If a prime $l\mid 2^a+1$, then the order of $2$ modulo $l$ divides $2a$ and does not divide $a$. Its dyadic valuation is therefore $h+1$. In particular $l\equiv1\pmod8$, so 2 is a square modulo $l$ and its order divides $(l-1)/2$. This proves $2^{h+2}\mid l-1$, including all lower-$t$ seed restrictions in H3. Thus $z\ge513$, $z\equiv1\pmod{32}$ and $z\equiv65\pmod{96}$. It is distinct from the previously chosen primes.

Adjoin $N=a-T-|R_0|-2\ge0$ distinct fresh odd primes outside $\{3,z\}\cup P\cup R_0$ to $R_0\cup\{z\}$, calling the resulting set $R$. There are $|R|=a-T-1$ elements. The primes in $P$ will have exponent one. Those in $R$ and two more primes $u,q$ will have repeated exponents. Choose a prime $u\equiv7\pmod{12}$ larger than every prime in $P\cup R$, all the numbers $p+1$ for $p\in P$, and $2^a+1$. Dirichlet's theorem permits any further lower bound on $u$.

## Assigning the original exponent balances

Take $L$ a common multiple of 32 and all $s-1$ with $s\in P\cup R\cup\{u\}$. For $s\in P\cup R$ write

$$b_s=v_s(2^a+1)+\sum_{p\in P}v_s(p+1).$$

For $s\in R$ choose $e_s>b_s$ a multiple of $L$. Set $e_s=1$ for $s\in P$. For $s\in P$ the finite input gives $b_s\le1$. The nonnegative integer $m_s=e_s-b_s$ is positive for $s\in R$. Since $z\notin P\cup R_0$, we have $b_z=v_z(2^a+1)$ odd, so $m_z$ is odd.

Choose a prime $q$ larger than $u$, $2^a+1$, every $s^{e_s}+1$ for $s\in R$, and every $p+1$ for $p\in P$, in the simultaneous reduced residue classes

- $q\equiv1\pmod3$ and $q\equiv1\pmod{2^{v_2(L)+1}}$;
- $q\equiv u-1\pmod{u^2}$;
- $q\equiv1\pmod s$ if $s\in P\cup R$ and $m_s=0$;
- $q\equiv s^{m_s}-1\pmod{s^{m_s+1}}$ if $s\in P\cup R$ and $m_s>0$.

The moduli are pairwise coprime and the specified classes are units, so CRT and Dirichlet's theorem give such a $q$. In particular $v_u(q+1)=1$ and $v_s(q+1)=m_s$ for $m_s>0$.

## Closing the balance at the second auxiliary prime

Since $q\equiv1\pmod4$ and $q\equiv-1\pmod u$ with $u\equiv3\pmod4$, quadratic reciprocity gives $(u/q)=(q/u)=(-1/u)=-1$. Thus the order $d=\operatorname{ord}_q(u)$ has $v_2(d)=v_2(q-1)\ge v_2(L)+1$. Let $E=(d/2)\,L_{\mathrm{odd}}$ where $L_{\mathrm{odd}}$ is the odd part of $L$. We have $L\mid E$ and $u^E\equiv-1\pmod q$. Put $k=v_q(u^E+1)\ge1$. Choose an odd integer $e_q\ge\max(3,k)$, coprime to every prime in $P\cup R\cup\{u\}$, and put

$$e_u=E q^{e_q-k}.$$

The odd-prime lifting-the-exponent formula gives $v_q(u^{e_u}+1)=k+(e_q-k)=e_q$. The choice of $q$ excludes its presence in every earlier component. Its own component is 1 modulo $q$. Hence this is exactly the $q$-valuation of the unitary sum.

Consider

$$n=2^a\prod_{p\in P}p\prod_{s\in R}s^{e_s}\,u^{e_u}q^{e_q}.$$

Every exponent $e_s$ for $s\in R$, and also $e_u$, is divisible by $L$. These components supply zero valuation at each prime in $P\cup R\cup\{u\}$, by Fermat's theorem at a different base, and by $s^{e_s}+1\equiv1\pmod s$ at the same base. For $s\in P\cup R$ with $m_s>0$, LTE gives $v_s(q^{e_q}+1)=v_s(q+1)+v_s(e_q)=m_s$. For the other $s$ we have $q^{e_q}+1\equiv2\pmod s$. Thus all valuations in $P\cup R$ have the required values. At $u$ the original seed and simple components are smaller than $u$. The sole contribution is $v_u(q^{e_q}+1)=1$. Since $e_u$ is a positive multiple of 32, this is the unique defect among primes dividing $n$.

Every repeated component contributes exactly one unit of dyadic valuation. For $R$ and $u$ this follows from the even exponents, and for $q$ it follows from $q\equiv1\pmod4$. Hence $v_2(\sigma^*(n))=T+|R|+2=a+1$. The number of prime factors of $n$ is $1+|P|+|R|+2=a+2+|P|-T$, which is odd. The finite product on $P$ already exceeds two, so $\sigma^*(n)/n>2$.

## Remaining H3 hypotheses

The repeated odd support is $S=R\cup\{u,q\}$. Its member 5 defeats the condition that every element be at least 128. The construction avoids 3 and gives every simple odd prime residue 1 modulo 3. Every prime in the support with residue 2 modulo 3 has even exponent, including 2. Neither helper is 2 modulo 3. The value of $a$ is a multiple of 128, so the four conditional clauses for nonzero dyadic residues through modulus 128 hold. The exponents at any of 257, 65537, 641 in $S$ are multiples of 32: none is $u$ or $q$, and any such member is in $R$. This verifies the three corresponding propagation clauses. Seven cannot be simple. Exact 5-adic balance, $4\mid a$ and $e_5\ge2$ give the required $5^2$-divisibility of the product excluding the components at 2 and 5.

Each prime of $R$ has positive supply from $q^{e_q}+1$. For the seed witness $z$ this supply has odd valuation $m_z$. The auxiliary $u$ has positive supply from $q$, and $q$ has positive supply from $u$. Hence all odd-supplier hypotheses hold. This verifies the claimed relaxation while leaving unitary perfection unresolved.

## A deficient variant

Use $P=\{19\}$ in the same construction. Here $T=v_2(20)=2$, $T-|P|=1$, and $v_{19}(20)=0$. Thus all the support, parity, supplier, and valuation arguments apply unchanged. Each repeated odd prime is at least 5 with exponent at least two. For $j\ge5$, $1+j^{-2}<(1-j^{-2})^{-1}$, and the bounding product over all integers telescopes to $\prod_{j=5}^\infty(1-j^{-2})^{-1}=5/4$. Therefore

$$\frac{\sigma^*(n)}n < (1+2^{-a})\frac{20}{19}\frac54=(1+2^{-a})\frac{25}{19}<2.$$

Consequently the relaxation admits arbitrarily large $a$ on both sides of the unitary-perfect ratio. In both constructions the discrepancy at $u$ certifies failure of the unitary-perfect equation.
