# Reciprocal deficits implied by prime-product lower bounds

Let \(q_1<q_2<\cdots\) be the eligible primes. The left and right tails have counts \(r,s\), products \(U,V\), and fixed bases of reciprocal sums \(a,b\) and products \(A_0,B_0\). Write \(Q_j=\prod_{i\le j}q_i\), \(S_j=\sum_{i\le j}1/q_i\), and \(k=r+s\). A solution implies \(U\ge K_L=bB_0Q_s/A_0\) and \(V\ge K_R=aA_0Q_r/B_0\) by the reduced-denominator identity.

When both counts are zero, the final product is simply the fixed base product. All tests involving a last rank below assume at least one new prime.

## Exact distinct-prime one-slot floor

Given only \(U\ge K_L\) and \(r>0\), the sharp floor on the largest left prime is \(q_m\), where
\[
m=\min\{j\ge r:\ \prod_{i=j-r+1}^{j}q_i\ge K_L\}.
\]
The product under cutoff \(q_j\) is maximized by its \(r\) largest eligible primes. These primes witness attainability at \(j=m\). The window products strictly increase, so the test permits binary search over a finite eligible span. An empty set of such ranks in a finite eligible list rejects the branch. Substituting \(1/q_m\) into the distinguished slot gives the earlier reduced-count joint bound. Swap the sides for the right floor.

## Deficit compensation

For sorted primes \(p_1<\cdots<p_r\) on a single side, \(p_i\ge q_i\). Suppose \(K_L>Q_r\). Put \(t_i=q_i/p_i\in(0,1]\). Then
\[
\sum_{i=1}^r(1/q_i-1/p_i)
\ge \frac{1}{q_r}\sum_{i=1}^r(1-t_i)
\ge \frac{1}{q_r}(1-\prod_{i=1}^r t_i)
\ge \frac{1}{q_r}(1-Q_r/K_L).
\]
The middle step follows by induction from \(1-uv=(1-u)+u(1-v)\). This is sharp for ordered real slots with \(p_i\ge q_i\). Keep \(p_i=q_i\) for \(i<r\) and take \(p_r=q_rK_L/Q_r\). Thus the discrete reciprocal sum is at most \(S_{r-1}+Q_{r-1}/K_L\), with equality only when the maximizing tuple is eligible. The real optimizer does not justify a rounding rule for the discrete extremum.

For a joint bound, sort the union as \(p_1<\cdots<p_k\) so \(p_i\ge q_i\). Let \(I_L,I_R\) be the rank sets on the two sides. For either side \(X\) with nonzero count and \(K_X>0\), the reciprocal loss on its own ranks is at least
\[
\frac{1}{q_{\max I_X}}\max\left(0,1-\frac{\prod_{i\in I_X}q_i}{K_X}\right).
\]
This follows from the same telescoping inequality restricted to \(I_X\). Write \(W_L=Q_k/Q_{k-r}\) and \(W_R=Q_k/Q_{k-s}\) for the maximal baseline side products. Define
\[
D_X=\frac{1}{q_k}\max(0,1-W_X/K_X)
\]
on sides with positive count and \(K_X>0\), and set \(D_X=0\) otherwise. For positive weights \(\lambda,\mu\),
\[
\lambda x+\mu y\le C(\lambda,\mu)-\lambda D_L-\mu D_R,
\]
where \(C(\lambda,\mu)\) is the weighted capacity of the \(k\) smallest eligible primes with the original counts. The losses are charged on disjoint ranks. The rank-specific correction can also be used before maximizing over permitted rank patterns. A right-hand side below \(2\sqrt{\lambda\mu}\) rejects the branch by weighted AM–GM. For nonnegative right-hand side and rational weights, the comparison uses exact squaring.

## Strict example against the exact one-slot floor

Use the first 58 primes as bases, assigning each successive prime to the side with smaller reciprocal sum and breaking ties to the left. Require 58 left and 70 right new primes, all greater than 99,809. The base has 28 primes on the left, including 2, and 30 on the right. The right final count is 100, meeting the parity condition. The 128th eligible prime is 101,323.

The exact left floor is \(H=1{,}246{,}561\). The 58-prime window product ending immediately before \(H\) falls strictly below \(K_L\), and the window ending at \(H\) reaches \(K_L\). The right constraint has \(K_R\le Q_{70}\). The reduced-count bound \(M(a+1/H,b;57,70)\) exceeds 1 by about \(1.02959413\times10^{-7}\).

Use \((\lambda,\mu)=(y_*,x_*)\), where \(x_*,y_*\) are the coordinates at that reduced-count bound. These weights satisfy \(\lambda>\mu>0\), giving \(C=\lambda(a+S_{58})+\mu(b+S_{128}-S_{58})\). The left deficit gives
\[
0<C-\lambda D_L<2\sqrt{\lambda\mu},\qquad
\frac{(C-\lambda D_L)^2}{4\lambda\mu}-1\approx-7.00456\times10^{-7}.
\]
The companion verifier uses exact integer and rational arithmetic for the window inequalities, strict signs, and rejection.

## Sharp continuous bound for a fixed coloring of the union ranks

The rank-specific losses are individually sharp if each side is allowed to ignore order across colors. For instance, put \(q_1=2,q_2=3\), with left rank 1, right rank 2, and \(K_L=5,K_R=3\). The left bound is reached at 5, which forces right rank 2 up to at least 5 as well. The right deficit formula alone permits that rank to stay at 3. Thus extremizing each color independently cannot in general give a sharp bound for the ordered union.

An exact continuous test can instead use vertices in logarithmic coordinates. Fix \(I_L,I_R\), relax the strict rank order to weak order, and put \(z_i=\log p_i\). Impose the linear inequalities
\[
z_i\ge\log q_i,\qquad
z_i\le z_{i+1},\qquad
\sum_{i\in I_X}z_i\ge\log K_X
\]
on nonempty sides with \(K_X>0\). For a side with zero slots compare its fixed product 1 directly with \(K_X\). The weighted tail reciprocal sum is the convex function \(\sum_i w_i e^{-z_i}\), where \(w_i=\lambda\) on \(I_L\) and \(w_i=\mu\) on \(I_R\).

The search can be made compact. Use a common upper bound \(z_i\le\log T\), where \(T\) is the maximum of \(q_k\) and the numbers \(K_X q_j/\prod_{i\in I_X}q_i\) for \(j\in I_X\) on sides with \(K_X>0\). Clipping each \(p_i\) at \(T\) preserves rank order and lower bounds. If a side has a clipped slot \(j\), its new product is at least \(T\prod_{i\in I_X\setminus\{j\}}q_i\ge K_X\). Clipping can only increase the objective. An eligible upper cutoff can also be enforced with a common cap. On the resulting compact polytope, convexity ensures that the maximum is attained at a vertex. This gives an exact finite vertex enumeration for a fixed coloring. With rational product thresholds and rational weights, each vertex objective is algebraic. Indeed the constraint matrix has integer entries, so vertex coordinates are rational linear combinations of logarithms of positive rationals. The weak-order relaxation has the same supremum as the strict-order relaxation in the absence of a prescribed finite upper cutoff. Multiply \(p_i\) by \((1+\epsilon)^i\) and let \(\epsilon\) decrease to zero.

At any vertex, partition the ranks into maximal contiguous blocks of equal \(z_i\). A block is anchored if it hits a rank lower bound or the common upper bound. The only possible lower-bound anchor is the final rank in the block, since the \(q_i\) strictly increase. There are at most two unanchored blocks. Otherwise the vectors of left and right rank counts in those blocks are linearly dependent, giving a nonzero direction along which to perturb their common values while preserving both product sums. A sufficiently small perturbation in either direction preserves all other inequalities and contradicts extremality. Thus for each ordered partition and its anchors, at most two block values need to be determined from binding product constraints.
