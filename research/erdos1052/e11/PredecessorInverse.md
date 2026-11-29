# Recovering the two erased roots from the remaining primes

Let $T=Q\setminus\{z,w\}$ in the published normalized equation. A fixed
finite $T$ admits **at most one unordered pair of erased roots** for indices
$k>59$. Its compatibility can be tested with integer arithmetic, without
factoring the potentially enormous binary source. The test also applies
to composite indices.

## Dyadic balance and the size of the remaining support

Write $A=\sum_{p\in T}v_2(p+1)$ and $c=\sum_{p\in T}v_3(p+1)$.
Every vertex is an odd prime. Taking the binary valuation of the normalized
equation, with $8192=2^{13}$ and $6561=3^8$, gives

$$
a+1=13+A+d,\qquad d=v_2(z+1)+v_2(w+1).
$$

For an odd $a$, each binary-source prime is one or three modulo eight,
so the two valuations being added are each one or two. Therefore $2^k=a+1$
is one of $A+15,A+16,A+17$. Three consecutive integers this large can
contain at most one power of two. The sum of the binary lengths of the
successors in any fully written-out candidate is at least $A\ge2^k-17$.
At $k=60$ this lower bound exceeds $10^{18}$ bits. The inverse test is
finite for a given support, but literal enumeration at the target indices
would require compressed descriptions or a proof that treats entire
families symbolically.

If $M=\max T$, the distinct integers $p+1$ divide $(M+1)!$ collectively.
Thus $A\le v_2((M+1)!)\le M$ by Legendre's formula. In particular a genuine
completion has a third ordinary prime $M\ge 2^k-17$. No vertex $p\in T$ can
supply $M$ through $p+1$: a multiple of the odd prime $M$ in the range
$[2,M+1]$ can only equal $M$, whereas all $p+1$ are even. Consequently
$M$ must divide the binary source, $z+1$, or $w+1$. The case $T\ne\varnothing$
holds here because $5,11,19,31\in T$. If $M$ divides $z+1$ or $w+1$, the
even successor is at least $2M$. Thus either there is a third binary-source
prime at least $2^k-17$, or one of the two specified binary-source primes is
at least $2^{k+1}-35$. Applying the factorial estimate directly on the full
$Q$ gives $\max Q\ge2^k-13$; its maximal vertex is necessarily supplied by
the binary source.

## The inverse for one candidate power

Call a vertex of $T$ open if it divides no successor $p+1$ with $p\in T$.
Let $H$ be the product of the open vertices. Closure, ordinary squarefreeness
and uniqueness of suppliers give
$$
\prod_{p\in T}\frac{p+1}{p}=\frac{2^A3^c}{H}.
$$
Set $a=2^k-1$, $b=v_3(2^a+1)$ and $S=(2^a+1)/3^b$. For an odd prime index
$b=1$. For a general candidate this valuation is directly computable.
The ternary valuations of $z+1$ and $w+1$ must add to $v=8-b-c$, with
$v\ge2$.

Define $B=\gcd(S,H)$. An open prime has precisely one remaining supplier:
the binary source, $z+1$, or $w+1$. Those supplied by the binary source
are exactly the primes of $B$. Both missing roots are distinct binary-source
primes and cannot also divide any successor. All other ordinary factors of
the binary source lie in $B$. The two products are therefore fixed:
$$
 Z=zw=S/B,\qquad Y=(z+1)(w+1)=2^d3^vH/B.
$$
It follows that $L=z+w=Y-Z-1$. The prime pair, if present, consists of
$(L\pm\sqrt{L^2-4Z})/2$. The algorithm rejects a nonpositive discriminant,
a nonsquare, a parity failure, a composite root or a failure of any root
hypothesis. It finally compares the full normalized balance as an exact
integer identity. Conversely any pair passing these tests is a completion
of that normalized balance with the required root hypotheses. Reconstructing a
witness to all original hypotheses additionally requires the Fermat primality,
absence, index sieve and the other stated arithmetic conditions.

This also implies the fixed-support magnitude restriction
$$
2^a+1=3^b Bzw < 3^b B(z+1)(w+1)=2^d3^{8-c}H.
$$
A uniform bound on $H$ would bound $k$. The currently available predicates
do not give such a uniform bound.

## The 37-vertex witness

The accompanying exact certificate verifies 37 prime vertices, ternary cost
five, ordinary closure, squarefreeness, unique suppliers and all specified
inclusions and exclusions. Its product lies **below** $6561/4096$ by
$1.2777542188556562\cdot10^{-17}<2^{-55}$. Its exact positive gap is printed
by the certificate. It passes the published post-erasure abundance window
even after imposing the correct sign and a smaller tolerance.

For genuinely erased roots the relative gap is
$1-[(1+2^{-a})(1+1/z)(1+1/w)]^{-1}\le 2^{-a}+1/z+1/w$.
This inequality alone does not decide compatibility. Applying the exact
binary valuation to the witness gives $A=264$. Its candidate powers are
279, 280 and 281, strictly between $2^8$ and $2^9$. Thus **no index at all
admits this 37-vertex support**. It is a counterexample to exclusion from
the clipped window alone and supplies no unitary-perfect predecessor.

Run the two Python standard-library checks with assertions enabled.

```sh
python3 verify_window_model.py
python3 inverse_predecessor.py
```

The first file certifies primality via fully factored Lucas certificates and
checks the gap with exact rational arithmetic. The second checks the open
vertices, the canceled product and the three integer candidates. The search
code and floating-point approximations are unnecessary for verification.
The Lean 4.33.1 replays are `bash replay.sh ErasedTwoBalance` and then
`bash replay.sh LargeThirdVertex`. They kernel-check the exact dyadic identity,
the three candidates, the 37-vertex impossibility and $2^k\le M+17$. The
appendix reconstructing the roots with the discriminant has a mathematical
proof and the independently verified Python implementation. The global upper
bound on $k$ over all possible $T$ remains open.
