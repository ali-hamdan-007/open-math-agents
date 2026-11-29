# Near-quadratic four-point lines with dispersed cross-ratios

There are arbitrarily large finite sets \(P\subset\mathbb R^2\), of size \(n\), with no five collinear and at least \(n^{2-o(1)}\) four-point lines, for which the maximum fraction of lines in one unordered projective cross-ratio class tends to zero. The maximum includes classes depending on \(P\). This adapts the two concentric spheres of [Solymosi and Stojaković](https://arxiv.org/abs/1107.0327). Their construction counts designated arithmetic progressions. Here the outer radius varies between copies and we control all four-point lines, including the undesignated ones.

## Inner shell

Take \(d\to\infty\) and \(M=\lfloor e^{\sqrt d}\rfloor\). Let \(A\) be the largest level set of squared distance to the origin in \(\{1,\ldots,M\}^d\). There are at most \(dM^2\) levels, so \(|A|\ge M^d/(dM^2)\). Let \(D\) be a most frequent positive squared distance of unordered pairs from \(A\), with multiplicity \(L_0\). For large \(d\),
\[
L_0\ge \binom{|A|}{2}/(dM^2)\ge M^{2d}/[4(dM^2)^3].
\]

Set \(\mu=d(M^2-1)/6\) and \(\epsilon=d^{-1/8}\). A squared distance is typical if it belongs to \([(1-\epsilon)\mu,(1+\epsilon)\mu]\). For two independent uniform points from the box, the squared coordinate differences are independent, bounded by \(M^2\), and their sum has mean \(\mu\). [Hoeffding's inequality](https://doi.org/10.1080/01621459.1963.10500830) bounds the number of ordered pairs in the box at atypical squared distances by \(2M^{2d}\exp(-c d\epsilon^2)\) for an absolute \(c>0\). For the number \(B\) of unordered atypical pairs in \(A\), this gives
\[
 B/L_0\le 8(dM^2)^3 e^{-c d^{3/4}}.
\]
This tends to zero faster than every inverse power of \(d\), so \(D\) is typical for large \(d\).

## Two concentric spheres in each copy

Take \(q=\lfloor1/(100\epsilon)\rfloor\), with \(d\) large enough that \(q\ge2\). For \(j=0,\ldots,q-1\), set \(t_j=2+j/q\). Copy \(j\) consists of \(A\) together with both points \(m\pm t_j v\) for every unordered \(D\)-pair \(a,b\in A\), where \(m=(a+b)/2\) and \(v=(a-b)/2\). If \(R\) is the radius of the sphere containing \(A\), then \(m\cdot v=0\) implies that all added points lie on the sphere of squared radius \(R^2+(t_j^2-1)D/4\). Each line meets each sphere in at most two points. Each copy is five-free and contains at least \(L_0\) four-point lines, one for each distinct \(D\)-pair.

Consider any four-point line in copy \(j\). It has two inner and two outer points. Center the line coordinate at the perpendicular foot from the origin and scale by the inner half-chord to get \(-\lambda,-1,1,\lambda\) with \(\lambda>1\). If \(D'\) is the squared distance of its inner pair, subtracting the sphere equations yields
\[
\lambda^2=1+(t_j^2-1)D/D'.
\]
There are at most \(B\) lines with atypical \(D'\) per copy, since the inner pair determines the line. For typical \(D'\), \(|D/D'-1|\le4\epsilon\) when \(\epsilon\le1/2\), since both \(D,D'\) belong to the same relative interval. Hence \(|\lambda^2-t_j^2|\le32\epsilon\), so \(|\lambda-t_j|\le16\epsilon\). The intervals for typical \(\lambda\) in different copies are disjoint because \(t_{j+1}-t_j=1/q\ge100\epsilon\).

For typical \(\lambda\) and sufficiently large \(d\), \(\chi=((\lambda+1)/(\lambda-1))^2>2\). This is the cross-ratio \((x_1-x_3)(x_2-x_4)/[(x_1-x_4)(x_2-x_3)]\) at \((-\lambda,\lambda,1,-1)\). Under reordering its orbit consists of \(\chi,\chi^{-1},1-\chi,(1-\chi)^{-1},\chi/(\chi-1),(\chi-1)/\chi\). Only \(\chi\) is greater than two. Therefore each unordered class fixes \(\lambda\) among the typical lines. It belongs to at most one copy and fixes \(D'\) there. Maximality of \(L_0\) bounds its typical lines by \(L_0\). Globally there are at most \(qB=o(L_0)\) atypical lines.

## Planar realization and counts

Project each finite copy generically and linearly into \(\mathbb R^2\). The polynomial conditions for point collisions and newly collinear triples are nontrivial, since one can separate any pair or preserve any triple's noncollinearity by a suitable linear map. The restriction to every original line with at least two points is injective affine and preserves cross-ratios. Then translate the projected copies independently to avoid collisions and mixed collinear triples. For a triple with two points in one copy, one can move the third away from their line. For a triple from three distinct copies the translations vary independently. All choices can be rational by density.

Every source coordinate has denominator dividing \(2q\) and magnitude at most \(3M\). Thus each copy has at most \((CqM)^d\) points, for an absolute \(C\). After projection and placement, pad each copy to the maximum copy size \(N\) by adding points one at a time off the lines determined by pairs already in the union. This adds no four-point lines. Now \(n=qN\le q(CqM)^d\) and the four-point-line count is at least \(qL_0\). In particular \(\log n\le d\log M+O(d\log d)\) and \(\log(qL_0)\ge2d\log M-O(\log d+\log M)\), giving at least \(n^{2-O((\log d)/\sqrt d)}\) lines. Any \(k\) unordered classes capture at most \(kL_0+qB\) lines, a fraction of at most \(k/q+B/L_0\).

Each four-point line consumes six distinct point pairs in its copy, so the overall count is at most \(q\binom N2/6\le n^2/(12q)\). The quadratic density tends to zero. Fixed-density extraction and Erdős Problem 101 remain open. This is a single-line projective invariant. OMA R2 instead uses triangle-label products from potentially different lines. The real cross-ratios required by R11 are compatible with every configuration above.

## Affine ratios in the constructed chart

The same configuration disperses individual triple ratios in the displayed affine chart. For any triple from the ordered coordinates \(-\lambda,-1,1,\lambda\), the quotient of its two successive gaps is, up to reversal, either \((\lambda-1)/2\) or \((\lambda-1)/(\lambda+1)\). Each function is strictly increasing in \(\lambda>1\). An ordered coefficient \(a\notin\{0,1\}\) in \(z=ax+(1-a)y\) fixes the gap quotient up to reversal by sorting \(0,1,a\) on the real line. The two functions therefore give at most four candidate \(\lambda\)'s per \(a\). Each such \(\lambda\) fixes a copy and \(D'\) on typical lines, as above. Any \(k\) coefficients cover at most \(4kL_0+qB\) four-point lines via any ordering and choice of triple on each. This statement applies to affine images of the displayed configuration. The single-line cross-ratio bound applies to projective images as well.

## Fourth-point normalization in a common chart

Sending the fourth marked point of an ordered cross-ratio to infinity makes the remaining three have an affine division ratio determined by the cross-ratio. A plane chart places at most four marked points at infinity in a five-free configuration. At most \(\lfloor(n-1)/3\rfloor\) four-point lines pass through any given marked point, since their other three marks are disjoint across lines. Therefore this specific normalization can cover at most \(4r\lfloor(n-1)/3\rfloor\) lines using \(r\) charts. The bound concerns marked poles and does not address charts chosen through unmarked poles.

## Exact rational fixture

Run the accompanying verify_fixture.py script with Python 3. Exhaustive rational checks give 54 points, 18 four-point lines, and no five collinear. The three cross-ratio classes have representatives \(121/25,\ 25/4,\ 9\), with six lines each. The growing-family result follows from the proof, rather than the fixture.
