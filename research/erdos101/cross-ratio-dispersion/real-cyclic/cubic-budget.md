# Secant budget for marks on a real cubic

Let $W$ be a finite real affine point set with at most four points on any line. Let $B\subseteq W$ be an anchor set of size $b$, and let $U\subseteq W\setminus B$ be a set of marked points, each on at least two distinct lines through pairs of anchors. Let $\Gamma$ be the zero set of a nonzero real polynomial of total degree three. Put $t=|B\cap\Gamma|$ and $k=|U\cap\Gamma|$. If $e$ is the number of real line components of $\Gamma$ containing exactly two anchors and two marks, then
$$
2k\le 2\binom b2-\binom t2+e,
\qquad 0\le e\le3.
$$
Every mark on a real line component belongs to $\Gamma$, so the definition of $e$ is unambiguous. The same inequality holds for a polynomial of degree at most three, with $e$ bounded by its degree.

For a secant $\ell$, write $a_\ell=|B\cap\ell|$, $t_\ell=|B\cap\Gamma\cap\ell|$ and $k_\ell=|U\cap\Gamma\cap\ell|$. If $\ell$ is not a line component, restricting the cubic polynomial to $\ell$ gives a nonzero univariate polynomial of degree at most three, so
$$
k_\ell\le\min(4-a_\ell,3-t_\ell).
$$
For $a_\ell=2$, the capacity is at most two for $t_\ell=0,1$ and at most one for $t_\ell=2$. Thus $k_\ell\le2\binom{a_\ell}{2}-\binom{t_\ell}{2}$. For $a_\ell\ge3$, the same right side is at least $\binom{a_\ell}{2}\ge3$, whereas $k_\ell\le4-a_\ell\le1$. If $\ell$ is a line component then $t_\ell=a_\ell$ and the right side is $\binom{a_\ell}{2}$. Five-freeness makes the only possible excess the case $a_\ell=k_\ell=2$, where it is exactly one. Each component is a distinct linear factor of the polynomial, giving the bound on $e$.

Sum the linewise inequality over all anchor secants. Each anchor pair occurs on exactly one secant, as does each pair of anchors belonging to $\Gamma$. The sum on the left is at least $2k$, since every curve mark uses at least two distinct secants. This proves the budget. In particular, the subtraction of one unit per on-curve anchor pair is the full linewise correction for noncomponent secants with exactly two on-curve anchors: such a secant can contain one additional curve point.

If the entire point set lies on the cubic, then $t=b$ and $k=|U|$. Suppose $n=|W|$, $b^2\le Cn$ and there are at least $\eta n^2$ carriers, each with a chosen triple of distinct marks. An unordered pair of marks identifies at most one carrier, so $3\eta n^2\le\binom k2$. Therefore
$$
2\sqrt{6\eta}\,n < 2k\le\binom b2+e\le \frac{Cn-b}{2}+e.
$$
It follows that $C\ge4$ along any sequence of these cubic families with $n\to\infty$ and $\eta\to1/6$. The explicit real cyclic construction gives $C=8$, so the infimum budget for cubic families approaching this density lies in $[4,8]$.

In fact, a reducible cubic carrying the whole set cannot support a sequence with a fixed positive carrier density. Choose a real factorization into a line and a polynomial of degree at most two. If the quadratic has real line factors then the whole set is on at most three lines and $n\le12$. Otherwise, every carrier with three points contains a point on the line component, since a line has at most two points of a quadratic with no line component. There are at most four available points on the line component, and at most $(n-1)/2$ carriers through any point because their other points are disjoint. Thus there are at most $2(n-1)$ carriers in this case. This also treats lower-degree factors or repeated factors by the same degree bound.

For the cyclic model, any anchor set $B\subseteq\mathbb Z/n\mathbb Z$ of size $O(\sqrt n)$ giving two distinct restricted unordered representations of all but $o(n)$ residues also gives a density-$1/6$ construction. For each represented residue, select two pairs of distinct anchors. Two distinct pairs with the same sum cannot share an anchor, since cancellation determines its partner. For a fixed anchor, its possible partners give at most $|B|-1$ marks using that anchor. Consequently the same collision sum as in the digit construction is $O(n^{3/2})$. A single restricted additive basis does not by itself establish the twice-covered condition. The gap $[4,8]$ uses only the proven digit construction and the cubic secant budget.
