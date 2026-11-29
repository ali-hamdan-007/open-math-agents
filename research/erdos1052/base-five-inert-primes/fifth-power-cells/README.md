# Fifth-power layers in the two-repeat branch

Let \(n\) be unitary perfect. Assume exactly two odd primes have valuation at least two, one is 5, and every odd prime of valuation one is different from \(2\bmod3\). Write \(e=v_5(n)=2^tu\), where \(t\ge1\) and \(u\) is odd. Every odd prime \(q\equiv2\bmod3\) dividing \(5^e+1\) divides \(n\), since \(5^e+1\mid 2n\). It cannot be simple and it differs from 5. Thus all such primes coincide with the other repeated prime if any occur.

## Fifth layers and the reciprocal branch

For any odd \(d\mid u\), set \(m_d=2^{t+1}d\) and \(C_d=\Phi_{m_d}(5)\), so \(5^e+1=\prod_{d\mid u}C_d\). The factor \(C_1=5^{2^t}+1\) is \(2\bmod4\). If \(d=3^i5^j>1\), every prime \(q\mid C_d\) is odd by this factorization applied with \(u=d\). Neither 3 nor 5 divides \(5^{2^td}+1\), so \(q\nmid m_d\). Reducing the factorization of \(X^{m_d}-1\) modulo \(q\), all roots remain simple. A root of \(\Phi_{m_d}\) cannot be a root of any proper divisor's cyclotomic polynomial, hence \(\operatorname{ord}_q(5)=m_d\). In particular these cells have disjoint prime supports, also disjoint from the odd prime support of \(C_1\). They are nonempty because \(\Phi_{m_d}(5)=\prod_\zeta(5-\zeta)\) over primitive \(m_d\)-th roots, and each absolute value is at least 4.

* If \(i>0\), then \(q\equiv1\bmod3\).
* If \(j>0\), then \(q\equiv1\bmod5\). Quadratic reciprocity gives \((5/q)=(q/5)=1\), so \(m_d\mid(q-1)/2\). Thus \(q\equiv1\bmod 2^{t+2}5^j\). Such a prime supplies no factor 5 to the unitary divisor sum, since \(q^f+1\equiv2\bmod5\) for every \(f\ge1\).

A stripping observation holds without restricting the other factors of \(u\). For any \(q\equiv2\bmod3\) dividing \(5^e+1\), the order is coprime to 3, so deleting all factors 3 from \(u\) preserves the divisibility, and the odd-exponent lifting-the-exponent lemma preserves its valuation because \(q\ne3\). Likewise for any \(q\equiv\pm2\bmod5\), deleting all factors 5 preserves the divisibility and its valuation. In the reciprocal case below the two stripping rules combine to preserve the entire odd part supported on primes \(2\bmod3\). If \(u_{0}\) is obtained by stripping both primes, the quotient \((5^{2^t u}+1)/(5^{2^t u_{0}}+1)\) is odd, and all its prime divisors are simple in \(n\) and \(1\bmod3\). In fact an odd divisor other than 5 can be repeated only if it is \(b\), and the valuation of \(b\) is unchanged by stripping.

Suppose the second repeated prime \(b\equiv2\bmod3\) has even exponent \(f\) and \(5\mid b^f+1\). Then \(\operatorname{ord}_5(b)=4\), since its order is a divisor of 4 and an even power is \(-1\), so \(b\equiv\pm2\bmod5\). Neither a cell with \(i>0\) nor a cell with \(j>0\) can contain \(b\). Every prime in those cells is simple in \(n\) and is \(1\bmod3\).

Put \(A=C_1/2\). It is \(1\bmod3\) and \(3\bmod5\). If it contains \(b\), that prime occurs to even valuation since it is the sole possible odd prime \(2\bmod3\) in \(A\). By the nonsquare residue of \(A\) modulo 5, it has a prime \(q\equiv\pm2\bmod5\) of odd multiplicity. This prime is simple in \(n\), since it cannot be \(b\) or 5. It also supplies no 5 in \(q+1\).

Consequently, if \(3^a5^c\mid u\), the reciprocal case gives at least \((a+1)(c+1)\) distinct simple odd primes from these cells, in addition to \(5,b\). At least \(1+(a+1)c\) of the simple primes supply no 5 to the unitary divisor sum. Taking the 2-adic valuation of the unitary perfect identity yields
\[
v_2(n)\ge (a+1)(c+1)+1.
\]
Indeed each of the \((a+1)(c+1)+2\) odd primes contributes at least one to \(v_2(2n)\). Without the reciprocal assumptions the support argument still gives \((a+1)(c+1)+1\) distinct odd primes counting 5, and \(v_2(n)\ge(a+1)(c+1)\).

## The standard Aurifeuillean calculation

With \(x=5^{2^t}\), the new cell at \(d=5\) is
\[
\Phi_{10}(x)=(x^2-3x+1)^2+5x(x-1)^2.
\]
The plus sign comes from applying the usual difference-of-squares identity for \(\Phi_5(X)\) at \(X=-x\). This gives no rational pair of factors. At \(t=2\), the cell actually factors as \(241\cdot632133361\), two primes \(1\bmod3\). The companion script proves the primality claims by trial division. This tests the claim about the new layer, since the \(t=2\), \(5\mid u\) branch is already excluded by the registered full argument.

## New certified restrictions at high levels

For \(18\le t\le256\), \(1\le j\le3\), and \(1\le k\le384\), the script tests \(q=1+2Mk\) with \(M=2^{t+1}5^j\), retaining \(q\equiv2\bmod3\) and \(q<M^2\). It requires \(5^{M/2}\equiv-1\bmod q\) and \(\gcd(5^{M/10}+1,q)=1\). At every prime factor of \(q\), the order divides \(M\), has full 2-primary part by the first test, and has full 5-primary part by the second. Thus every prime factor exceeds \(M>\sqrt q\), which certifies the primality of \(q\). The final test gives \(q^2\nmid5^{M/2}+1\).

The odd part of \(5^{M/2}+1\) is \(1\bmod3\). Dividing it by its single factor of \(q\) gives an odd integer \(2\bmod3\) coprime to \(q\), with a distinct prime divisor \(2\bmod3\). Therefore \(5^j\nmid u\) at that level \(t\), using only the rank-two hypotheses. Both witnesses propagate to the full exponent when \(5^j\mid u\).

The following table takes the smallest \(j\) found per \(t\), omitting the levels already wholly excluded by the two searches in the preceding checkpoint in [the dyadic sieve](../dyadic-sieve/README.md).

| Forbidden divisor of \(u\) | Exact levels \(t\) |
| --- | --- |
| \(5\) | 47, 113 |
| \(25\) | 18, 22, 31, 54, 55, 74, 178, 188, 225 |
| \(125\) | 43, 61, 108, 138, 160, 251 |

The registered parent #66348 already forbids 5 in the two low levels and does not state a divisor condition of this type in the high branch. The earlier small-prime scan could in principle encounter quadratic-residue witnesses, but its additional \(q>10^6\) progression restricts \(q\equiv\pm2\bmod5\) and therefore misses every witness of exact odd order divisible by 5. The later full-level search in that checkpoint searches odd order 1 only. The prior reciprocal progression in the earlier order-obstructions checkpoint also restricts \(q\equiv\pm2\bmod5\) and produces odd orders coprime to 5.

Run python3 scan.py to replay all 26 rows in scan.out.

## Next question

Can exact-order cells of index divisible by 5 be combined with the 5-adic source count in the unitary perfect identity to rule out \(5\mid u\) for infinitely many levels by a uniform argument? The residue and count statements here restrict the supplying primes, but do not bound the total 5-adic valuation of the remaining sources. The clean example at \(t=2\) prevents a blanket claim that the first fifth-power cell contains an inert prime. A complementary finite search can raise the cofactor cutoff or admit cells with \(d=5^j r\), \(r\) odd and coprime to 15.
