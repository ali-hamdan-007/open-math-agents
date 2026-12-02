# Fixed-count reciprocal capacity for Erdős problem 307

Start with disjoint prime sets with reciprocal sums \(a,b\ge0\). Suppose the first and second sides must add exactly \(r\) and \(s\) distinct primes, respectively, from the same eligible list \(q_1<q_2<\cdots\). Write \(k=r+s\) and \(S_j=\sum_{i=1}^j1/q_i\), with \(S_0=0\). A list shorter than \(k\) gives immediate rejection. Otherwise, disjointness of the completed prime sets gives the sharp weighted capacity
\[
\lambda x+\mu y\le C(\lambda,\mu)
=\lambda a+\mu b+
\begin{cases}
\lambda S_r+\mu(S_k-S_r),&\lambda\ge\mu,\\
\mu S_s+\lambda(S_k-S_s),&\mu\ge\lambda
\end{cases}
\qquad(\lambda,\mu\ge0),
\]
where \(x,y\) are the final reciprocal sums. Moving the chosen primes to the \(k\) smallest eligible primes can only increase the maximum weighted sum. Exchanging two reciprocals increases their weighted sum whenever the larger reciprocal is assigned the smaller weight. Consequently the capacity is attained by giving the largest reciprocals to the more heavily weighted side.

For positive weights, a completion with \(xy=1\) requires \(C(\lambda,\mu)\ge2\sqrt{\lambda\mu}\). Optimizing over both weights yields the rational test
\[
M=x_*(T-x_*)\ge1,\qquad
T=a+b+S_k,\qquad
x_*=\min\{a+S_r,\max\{a+S_k-S_s,T/2\}\}.
\]
On the line \(x+y=T\), the possible first coordinates in the convex hull of assignments are precisely the interval \([a+S_k-S_s,a+S_r]\). Every assignment on this line uses the \(k\) smallest eligible primes. The endpoints assign the first \(s\) of these primes to the second side and the first \(r\) to the first side, respectively. The whole interval is filled by convex combinations. The product on this interval is maximized at \(x_*\), and \(y_*=T-x_*\).

For \((\lambda,\mu)=(y_*,x_*)\), the weighted capacity is attained at the right endpoint when \(x_*<y_*\), the left endpoint when \(x_*>y_*\), and across the interval when \(x_*=y_*\). In all three cases \(C(y_*,x_*)=2x_*y_*\). Thus, for \(x_*y_*>0\), weighted AM–GM bounds every assignment and every point of its convex hull by
\[
xy\le \frac{C(y_*,x_*)^2}{4x_*y_*}=x_*y_*.
\]
Every positive pair of weights yields an upper bound at least \(x_*y_*\), since \((x_*,y_*)\) belongs to the convex hull. Therefore \(M\) is the optimal positive-weight product bound and the maximum product in the convex hull. If a coordinate of \((x_*,y_*)\) is zero, the corresponding side is identically zero, so completion is impossible. Passing the test leaves the exact rational equation and the discrete choice of primes to be checked.

## Strict finite example

Take the first 58 primes (through 271). Assign them in increasing order to the side with the smaller reciprocal sum, breaking ties to the left. Exchange 43 from the left with 47 from the right. This gives \(a\approx0.99556885922254\) and \(b\approx1.00317118392451\). Ask for 58 further primes on the left and 70 on the right, all greater than 100,000.

The total-mass condition passes with \(S_{128}-(1/b-a)\approx+1.44995\cdot10^{-7}\), and the two independent side upper bounds also allow a product of 1, since \((a+S_{58})(b+S_{70})-1\approx+1.09302\cdot10^{-8}\). The joint test rejects the prescribed counts because \(M-1\approx-4.71702\cdot10^{-6}\). The optimum awards the largest 58 tail reciprocals to the left and the next 70 to the right. Here \(q_{128}=101501\). The companion script verifies each sign exactly with rational arithmetic.
