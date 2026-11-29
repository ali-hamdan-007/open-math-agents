# Nine-point real obstruction to the characteristic-three witness

This note uses the good carriers from `../wave2/twelve-anchor-curve-capture.md`. Let \(t\) be the summand dimension and \(N_0=3^t\), so the whole characteristic-three parameter space has \(N=N_0^2\) points.

## An affine plane of good carriers

For a parameter line with base point \((a,b)\) and direction \((c,e)\), the source's goodness test is equivalent to \(c,e,e-c\ne0\), \(b\notin\operatorname{span}(c,e)\), and \(a+rc\ne0, b-a+r(e-c)\ne0\) for each \(r\in\mathbb F_3\). The condition on \(b\) is invariant along the line, and it implies all second coordinates are nonzero.

For \(t\ge3\), choose a two-dimensional subspace \(E\le\mathbb F_3^t\) and \(w\notin E\). The affine plane
\[
 P=\{(-w+c,w-c):c\in E\}
\]
has nine points and twelve good lines. All its points satisfy \(b=-a\notin E\) and \(b-a\notin E\). Every nonzero direction is of the form \((d,-d)\), \(d\in E\setminus\{0\}\), and meets the direction test. For each line, \(b\notin E\) proves \(b\notin\operatorname{span}(d,-d)\).

Conversely the second projection of the direction space of a completely good plane must be injective, since every parameter direction of the plane has nonzero second component. This rules out \(t<2\). At \(t=2\) the projection must be surjective, so the plane contains a point with zero second component, also impossible. Thus the minimum combinatorial \(t\) is 3. The finite-field coordinate embedding in the source assumes even \(t\), so the first member of that construction with such a plane has \(t=4\).

The source's exact line count, divided by \(N(N-1)/6\), gives good-line fraction
\[
 f=\frac{(N_0-3)(N_0-6)(N_0-8)}{N_0^2(N_0+1)}.
\]
An affine plane chosen uniformly has on average \(12(1-f)\) bad lines, since every parameter line lies in the same number of planes. Hence at least a fraction \(1-12(1-f)=1-O(3^{-t})\) of parameter planes are completely good.

## Pappus forces a missing triple

Consider an injection of \(\mathrm{AG}(2,3)\) into a five-free real point set. A parameter line is retained when its three images are collinear. If all twelve are retained, every pair of the nine real points lies on a line containing at least three of them, contrary to Sylvester–Gallai because five-freeness excludes nine collinear points. In fact, at least two parameter lines are omitted, and exactly two omissions must be parallel.

To prove the stronger claim, take an omitted line \(L\) as \(y=0\) in parameter coordinates, and use the two other parallel lines, \(y=1,2\), as the Pappus bases. For any \(s\in\mathbb F_3\), label points on the two bases by \(A_i=(i,1)\) and \(a_i=(i+s,2)\). For each pair of distinct indices \(i,j\), the parameter lines \(A_i a_j\) and \(A_j a_i\) intersect at \((-(i+j+s),0)\). The three resulting points are the points of \(L\). The six cross-lines used by Pappus avoid the parallel class of the three matched connectors \(A_i a_i\). Their common direction is \((s,1)\), which can be any of the three directions transverse to \(L\). If \(L\) is the only omission, choose any \(s\). If there is a second omission transverse to \(L\), choose \(s\) to avoid its direction. Both bases and all six cross-line triples are then retained. Their geometric images are the Pappus incidence pattern: bases are distinct by five-freeness, and the two cross-lines in each pair are distinct since coincidence would place their four endpoints and the specified third point on one line. Pappus forces the three images of \(L\) collinear, a contradiction.

The ten retained triples with two parallel omissions are realizable. One realization comes from the nine points on the acnodal cubic parametrized by
\[
 [X:Y:Z]=[\cos\theta:\sin\theta:\cos^3\theta],
 \quad \theta_j=\pi/6+j\pi/9\quad(0\le j<9).
\]
For distinct \(i,j,k\), their points are collinear exactly when \(i+j+k=0\pmod{9}\). In the chart \(Z\ne0\), write \(u=\tan\theta\); the point is \((1+u^2,u(1+u^2))\). A line \(AX+BY+CZ=0\) with \(B\ne0\) has three distinct such points exactly when the sum of pairwise products of their \(u\)'s is 1, by Vieta's relations, equivalent to \(\cos(\theta_i+\theta_j+\theta_k)=0\). A line through the point with \(\cos\theta=0\) has \(B=0\), and two finite parameters on such a line are negatives, giving the same test. The polynomial degrees also exclude four collinear points. There are ten triples: of 81 ordered solutions of \(i+j+k=0\), exactly \(3\cdot9-2\cdot3=21\) have a repeated entry. The ordinary pairs are the two disjoint three-cycles of \(i\mapsto -2i\pmod{9}\), since a pair has no distinct third entry exactly when the candidate third equals one of the given entries. Adding the ordinary triangles completes the configuration to a Steiner triple system, which is \(\mathrm{AG}(2,3)\) by the identification below. A real projective change of coordinates can put all nine points in an affine chart.

## A nine-mark constraint without parameter labels

Every nine points of a five-free real point set determine at least six ordinary lines relative to that nine-point subset. This sharp bound is related to the classical nine-tree orchard maximum \(t(9)=10\) for lines containing exactly three of the nine points. See [Burr, Grünbaum and Sloane, “The orchard problem,” *Geometriae Dedicata* 2 (1974), 397–424](https://neilsloane.com/doc/Me34.pdf), Fig. 1 and Table I. The ordinary-line bound accounts for four-point lines as follows.

Let \(t_i\) count lines meeting the subset in \(i\) points. Melchior's inequality and pair counting give \(t_2\ge3+t_4\) and \(36=t_2+3t_3+6t_4\). If \(t_2<6\), then \(t_2=3\), \(t_4=0\), and \(t_3=11\). The ordinary pairs form a 3-cycle, since each point has even degree in the ordinary-pair graph (the other incident pairs are covered two at a time by triple lines). Adding this triangle as an abstract triple gives a Steiner triple system on nine points. Its triples form the affine plane of order three: for any triple, nine other triples meet it and the remaining two disjoint triples partition its complement (each outside point lies on three triples meeting the given triple and on one missing it). These partitions give the four parallel classes. Choose two classes as rows and columns of a \(3\times3\) grid. The remaining six triples must be the six distinct permutation transversals, which are the six lines of the other two directions in \(\mathbb F_3^2\). This would realize eleven of the twelve lines with the ordinary triangle as sole omission, ruled out above.

It follows that at most ten complete chosen carrier triples are contained in any nine marked points \(U\). Each chosen triple consumes three distinct pairs, the pairs consumed by distinct carriers are disjoint, and at least six of the 36 pairs are locally ordinary. The estimate holds regardless of whether a locally ordinary line contains additional points outside the nine. The statement supplies a local constraint on any real witness hypergraph. The ordinary-line bound applies within the subset. A separate global argument would be needed to bound the carrier count by a fixed fraction below \(inom{|U|}{2}/3\).

## A quantitative obstruction across all parameter planes

Suppose now that all \(N=3^m\) points of \(\mathbb F_3^m\), \(m\ge2\), are labeled by distinct points of a five-free real set. Let \(\delta\) be the fraction of parameter lines whose images fail collinearity, and let \(D=(N-1)/2\) be the number of lines through a parameter point.

For a parameter plane with \(k\) omitted lines, let \(I\) be the number of intersecting omitted-line pairs. Then
\[
 I\le \frac{27}{5}(k-2).
\]
Indeed \(k\ge2\), and \(I=0\) when \(k=2\) by Pappus. For \(3\le k\le9\), use \(I\le\binom{k}{2}\le27(k-2)/5\). For \(k=10,11,12\), distribute the omitted lines among the four affine parallel classes of capacity three. The minimum numbers of parallel pairs are respectively 8, 10 and 12, giving upper bounds 37, 45 and 54 on \(I\).

Let \(r(p)\) be the omitted lines through a parameter point \(p\). The mean of \(r(p)\) is \(\delta D\). Every pair of intersecting lines determines exactly one affine 2-plane. Since such a plane has 54 intersecting pairs, the number of parameter affine planes is \(N\binom{D}{2}/54\). The average \(I\) is therefore at least
\[
 \frac{N\binom{\delta D}{2}}{N\binom D2/54}
 =54\frac{\delta(\delta D-1)}{D-1}
\]
by convexity of \(x(x-1)/2\). The average of \(k\) is \(12\delta\) by line-plane incidence. Comparing bounds yields
\[
 (\delta-1)(10D\delta-2D+2)\le0,
 \qquad
 \delta\ge\frac{D-1}{5D}.
\]
Thus at least a fraction \(1/5-O(1/N)\) of all parameter triples must lose collinearity. For the characteristic-three source with good-line fraction \(f\), at least a fraction \(\max(0,[(D-1)/(5D)-(1-f)]/f)\) of its good carriers must lose collinearity, which is \(1/5-O(3^{-t})\). This bound concerns realizations carrying the original parameter labels and is independent of the choice of witness anchors. An arbitrary real witness hypergraph need not come with such a labeling.

Run `python verify.py` to verify the Pappus incidence tables, the local omission-pair inequality over all local masks consistent with the two-omission condition, all 1,170 planes at \(t=2\), and the constructed plane at \(t=3\).
