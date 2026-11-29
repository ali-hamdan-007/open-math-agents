# Signed cyclotomic factors in the 1052 balance

Let $m=a/2$ be odd, $c$ be odd, $u_c=\prod_{p\mid c}(1+p^{v_p(c)})$,
and assume the target's balance equation. Put $A=4^m+1$, $C_d=|\Phi_d(-4)|$
for $d\mid m$, and $s_d=1$ for squarefree $d$, zero otherwise.
Write $E$ for the exact target sum, including truncated subtraction.
Write $\Omega_R(N)$ for the number of prime factors in residue set $R$, counted
with multiplicity.

## Two Gaussian factors per order

With $w=1+i$, put
$$
F_+(n)=N(w^n+1),\qquad F_-(n)=N(w^n-1),\qquad
G_{d,+}=N(\Phi_d(-w)),\qquad G_{d,-}=N(\Phi_d(w)).
$$
For odd $n$, $F_\pm(n)=\prod_{d\mid n}G_{d,\pm}$. The plus sign uses
$-w$ because $n$ is odd. Moreover $F_+(n)F_-(n)=N((2i)^n-1)=4^n+1$.
Factoring $4^n+1=\prod_{d\mid n}C_d$ and cancelling inductively gives
$G_{d,+}G_{d,-}=C_d$. All primes in these factors are $1\bmod4$, since $4^n+1$
is a square plus one.

Define $t_d=s_{d/3}$ when $3\mid d$, and zero otherwise. The parity of the
number of $5\bmod8$ prime factors in $G_{d,+}$ is $s_d\mathbin{\mathrm{xor}} t_d$.
For $G_{d,-}$ it is $t_d$. Indeed
$$
F_\pm(n)=2^n+1\ \pm\left(\frac2n\right)2^{(n+1)/2}.
$$
Modulo 8 the two signs give $(5,1)$ at $n=1$, $(5,5)$ at $n=3$,
and $(1,1)$ for all odd $n\ge5$. Identify the group $\{1,5\}\bmod8$
with addition modulo 2, then apply divisor Möbius inversion. The coefficient
$\mu(k)\bmod2$ equals $s_k$.

## Exact bound for pairs on the same Gaussian side

Call a prime ordinary if it divides $A$ and does not divide $c$. The balance
equation forces each ordinary prime into $S$ with multiplicity one in $A$.
If it divides $C_d$, its order on base $-4$ equals $d$. To see this, let
$e\mid d$ be its order. If $e<d$, it also appears in some $C_f$ for
$f\mid e$, contradicting multiplicity one. Thus each ordinary prime has a
unique divisor block and a unique Gaussian side.

Let $b_{d,j}$ count ordinary $13\bmod24$ primes in $G_{d,j}$, and put
$$
 P_G=\sum_{d\mid m}\sum_{j\in\{+,-\}}\lfloor b_{d,j}/2\rfloor,\qquad
 K=\mathbf1_{9\mid m}\,2^{\omega(m)}.
$$
Let $X$ count the $13\bmod24$ occurrences in $A$ supported on $c$;
let $Y$ count *all* $5\bmod24$ occurrences in $A$. Then
$$
 \boxed{-Y\ \le\ E-2P_G-K\ \le\ 2X+Y.}
$$
In particular $K\le T$ under the target's bound. For the proof, denote the
two predicted parity bits by $h_+,h_-$. Both bits are 1 precisely when
$d=9k$ with $k$ squarefree and coprime to 3. Consequently
$h_++h_--s_d=2\mathbf1_{d=9k,\ k\ \mathrm{squarefree},\ 3\nmid k}$,
whose sum is $K$.

Write $x_j,y_j$ for the local contributions to $X,Y$, and suppress $d$.
Since $5\bmod8$ primes here are exactly $5,13\bmod24$,
$b_j+x_j+y_j\equiv h_j\pmod2$. Hence
$|(b_j\bmod2)-h_j|\le x_j+y_j$.
If subtraction in $E$ does not truncate, the block discrepancy equals
$\sum_j(x_j+(b_j\bmod2)-h_j)$, between $-\sum_jy_j$ and
$\sum_j(2x_j+y_j)$. Truncation can occur only if $s_d=1$ and every
$b_j,x_j$ vanishes. The block discrepancy is then zero since $h_++h_-=1$.

For a bound independent of $m$, $X\le\Omega_{13\bmod24}(c)$ and
$$
 Y\le\Omega_{5\bmod24}(c)+v_3(c)+\mathbf1_{3\in S}-v_3(u_c).
$$
Indeed, occurrences supported on $c$ consume valuations on the right side
of the balance. Each remaining $5\bmod24$ factor lies in $S$ and uses
at least one unit of $v_3(\prod_{p\in S}(p+1))$. Taking the 3-adic valuation
of the balance gives this budget since $3\nmid A$.

## A bound on the exponent mass of two residue classes

For odd $n$, put $\chi(n)=(-2/n)$, equal to $+1$ for $1,3\bmod8$
and $-1$ for $5,7\bmod8$. The formula for $F_\pm$ above gives
$F_+(n)\equiv-\chi(n)\pmod3$ and $F_-(n)\equiv\chi(n)\pmod3$.
For each odd prime power $p^j\mid m$, both ratios
$G_{p^j,\pm}=F_\pm(p^j)/F_\pm(p^{j-1})$ are therefore $\chi(p)\bmod3$.
If $p\equiv5,7\bmod8$, each side contributes at least one $2\bmod3$ prime
occurrence. Distinct prime powers give distinct divisor blocks, and the block
$d=1$ supplies a further occurrence of 5. Thus
$$
 1+2\sum_{p\equiv5,7\bmod8}v_p(m)
 \ \le\ \Omega_{2\bmod3}(A)
 \ \le\ \Omega_{5\bmod12}(c)+v_3(c)+\mathbf1_{3\in S}-v_3(u_c).
$$
The right inequality again follows by taking valuations in the balance.
The only $2\bmod3$ primes of $A$ are $5\bmod12$. This leaves the
exponent mass on $1,3\bmod8$ primes untreated by this estimate.

The companion script `check_gaussian.py` evaluates and factors both Gaussian
norms independently for every odd $d\le51$ and checks the sign conventions,
parities, prime-power character, and integer factorization identities.
