# Product-ratio pruning for fixed prime counts

Let \(a,b\) be the reciprocal sums of the two fixed base sets, and let \(A_0,B_0\) be their products. Write \(r,s\) for the required new counts, \(U,V\) for their prime products, and \(q_1<q_2<\cdots\) for the eligible primes. Set \(Q_j=\prod_{i=1}^j q_i\) with \(Q_0=1\).

For a set of distinct primes, the numerator of its reciprocal sum over the product denominator is nonzero modulo each prime factor of that denominator. Thus the sum is in lowest terms. If the final sums \(x,y\) satisfy \(xy=1\), their lowest-term fractions are reciprocals. In particular,
\[
x=\frac{B_0 V}{A_0 U},\qquad y=\frac{A_0 U}{B_0 V}.
\]
Since \(x\ge a\), \(y\ge b\), \(U\ge Q_r\), and \(V\ge Q_s\), every completion satisfies
\[
U\ge \frac{b B_0 Q_s}{A_0},\qquad
V\ge \frac{a A_0 Q_r}{B_0}.
\]
For \(r>0\), the largest new left prime \(L\) satisfies \(L^r\ge U\). In particular for any positive integer \(H\) such that \(H^r\le b B_0 Q_s/A_0\), one new left reciprocal is at most \(1/H\). Reversing left and right gives the bound from \(H^s\le a A_0 Q_r/B_0\) when \(s>0\). If the count on a side is zero, its tail product is 1 and its product lower bound can be compared directly to 1.

Denote the earlier joint convex product bound for base sums \(a,b\) and counts \(r,s\) by \(M(a,b;r,s)\). If a left slot has reciprocal at most \(1/H\), every completion satisfies
\[
xy\le M(a+1/H,b;r-1,s).
\]
Remove the distinguished left prime and increase its reciprocal to \(1/H\). This raises the product since both sums are nonnegative. The other primes give a disjoint assignment of the stated reduced counts from the original eligible list. Allowing the distinguished prime in that list relaxes the bound. The argument is symmetric for a right slot. If an upper prime cutoff lies below \(H\), the forced prime alone rejects that branch.

## Exact strict example

Use the first 58 primes in increasing order, assigning each to the side with the smaller current reciprocal sum and breaking ties to the left. The base has 28 left primes, including 2, and 30 right primes. Require \((r,s)=(58,70)\) new primes, all greater than 100,000. The right final count is 100, consistent with parity. Every right prime is odd, so the numerator over the product denominator is congruent to the right count modulo 2, and this numerator must equal the even left prime product.

The earlier joint bound passes, with \(M(a,b;58,70)-1\approx+6.63860\cdot10^{-6}\). The companion script checks the strict inequality
\[
10^{348}<\frac{bB_0Q_{70}}{A_0}.
\]
Thus at least one new left prime exceeds \(10^6\). Replacing that slot's reciprocal by at most \(10^{-6}\) makes the strengthened joint bound \(M(a+10^{-6},b;57,70)-1\approx-2.23049\cdot10^{-6}\). It rejects the prescribed counts even with no upper cutoff. All comparisons use exact rational arithmetic.
