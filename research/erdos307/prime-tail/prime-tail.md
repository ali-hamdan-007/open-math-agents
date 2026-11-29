# A reciprocal-mass obstruction to sparse prime tails

Consider the exact equation \(xy=1\), where \(x,y\) are reciprocal sums of finite prime sets. Fix a base split with reciprocal sums \(a,b\ge0\) and \(ab<1\). Consider completions using only new primes greater than \(Y\), where \(Y\) exceeds every base prime. The minimum possible added mass in the continuous problem is
\[
\Delta(a,b)=
\begin{cases}
2-a-b & \max(a,b)\le1,\\[2mm]
1/\max(a,b)-\min(a,b)&\max(a,b)>1.
\end{cases}
\]
Indeed, the final sums \(x\ge a,y\ge b\) with \(xy=1\) have \(x+y\ge2\), with equality at \(x=y=1\) when feasible. If \(a>1\), the function \(x+1/x\) is increasing for \(x\ge a\), so the minimum occurs at \((x,y)=(a,1/a)\). The case \(b>1\) follows by exchanging sides.

The two prime sets of any exact witness are disjoint. For a finite set of distinct primes, the numerator after clearing the product denominator is coprime to that denominator, by reduction at each prime factor. Since the two reciprocal sums are reciprocals, either product denominator equals the numerator of the other, and any shared prime contradicts this coprimality.

Let \(q_1<q_2<\cdots\) be the primes greater than \(Y\). Every completion with \(k\) new primes satisfies
\[
\sum_{i=1}^{k}\frac1{q_i}\ge\Delta(a,b).
\]
This is exact and computable. If this inequality first holds at \(k=h\), then every completion uses at least \(h\) new primes and has maximum prime at least \(q_h\). If the base partition is unknown, use the weaker universal threshold \(\max(0,2-a-b)\) whenever it is positive.

## Asymptotic obstruction

Keep the base fixed and let \(Y\) grow. Let \(X\) be the maximum new prime in an exact completion. By Mertens's theorem for primes,
\[
\Delta(a,b)\le \sum_{Y<p\le X}\frac1p
 =\log\log X-\log\log Y+o(1).
\]
Consequently \(X\ge Y^{\exp(\Delta)-o(1)}\). Applying the same estimate to the finite cutoff \(q_h\) above gives \(q_h\ge Y^{\exp(\Delta)-o(1)}\); since \(\Delta>0\), the prime number theorem now gives \(h=\pi(q_h)-\pi(Y)\ge Y^{\exp(\Delta)-o(1)}\). In particular, a witness using only primes greater than \(Y\) needs both a maximum prime and a support cardinality at least \(Y^{e^2-o(1)}\).

If all primes exceed \(Y\) and one side contains at most \(r\) primes, its reciprocal sum is at most \(r/Y\) and the other sum is at least \(Y/r\). The same argument strengthens each lower bound to \(Y^{\exp(Y/r-o(1))}\), for fixed \(r\) and \(Y\) tending to infinity. The \(o(1)\) in the exponent follows from the Mertens remainder evaluated at two cutoffs each at least \(Y\); it does not depend on how large the maximum prime may be.

For a fixed base, the exponent \(\exp(\Delta)\) is sharp for approximating the identity to error \(O(1/Y)\). For any fixed \(\epsilon>0\), the primes between \(Y\) and \(Y^{\exp(\Delta+\epsilon)}\) offer reciprocal mass \(\Delta+\epsilon+o(1)\). Let \(x_*,y_*\) be the minimizing continuous pair. Allocate consecutive primes from that interval to the first side until its sum first reaches \(x_*\), and then use fresh primes until the second sum first reaches \(y_*\), skipping a side that needs no additional mass. Each last addition overshoots by less than \(1/Y\), and the combined overshoots fit the available surplus for large \(Y\). The resulting product differs from \(1\) by \(O(1/Y)\). This approximation gives no way to force the rational product to equal \(1\).

## Finiteness at prescribed support size

A proper sorted prefix of any exact solution has \(ab<1\). If \(k\) further primes remain, the smallest of them is at most \(k/\Delta(a,b)\). Applying this bound at each prefix gives a finite exact search for any prescribed number of primes, without an input bound on their values. An explicit global bound follows as well: if the desired total cardinality is \(K\ge2\), put \(Z=\prod p\) over the current prefix. The quantity \(1-ab\) has denominator dividing \(Z\), so it is at least \(1/Z\). The formula above gives
\[
\Delta(a,b)\ge \frac{1-ab}{\max(1,a,b)}\ge \frac1{KZ}.
\]
The next prime is at most \(K^2Z\), and the product of the extended prefix is at most \(K^2Z^2\). Iterating bounds the largest prime by \((K^2)^{2^{K-1}}\). This bound is too large for generic exhaustive computation, and it leaves the number of primes unrestricted.

## Exact sample

For the first 58 primes, followed only by primes greater than 100,000, the companion script computes the smallest possible tail count implied by reciprocal mass alone. It performs exact rational comparisons before and after the threshold, both for an arbitrary partition of the base (at least 127 additions and a prime at least 101,489) and for the existing greedy partition (at least 128 additions and a prime at least 101,501). The calculation is separate from the prior reciprocal-budget tests in which only one new prime had to exceed 100,000.

The previous closing-frame searches solve arithmetic constraints stronger than these mass bounds for their chosen short tails. The direct argument here controls arbitrarily late sparse tails but leaves arbitrarily long tails possible. It gives no route from a local split or a near-equality to an exact prime witness.
