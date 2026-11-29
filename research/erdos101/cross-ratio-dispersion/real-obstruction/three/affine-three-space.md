# Omissions in the affine three-space of order three

Let a set of lines of \(\mathrm{AG}(3,3)\) be omitted and suppose that every affine plane contains at least two omissions, with the two parallel whenever the count is exactly two. Then at least 24 of the 117 lines are omitted, and 24 is attainable under these plane conditions. The conditions hold when points are injected into a five-free real set and a line is omitted exactly when its three images fail collinearity. This follows from the Pappus argument in the accompanying nine-point note.

## Lower bound

The affine three-space has 27 points, 117 lines, and 39 planes. There are 13 line directions and 13 plane orientations. Each plane orientation is a two-dimensional linear subspace containing four line directions. Its three affine translates partition the lines with those directions. Each line direction lies in four orientations. Two distinct line directions span a unique orientation.

Write \(m\) for the number of omitted lines and \(m_d\) for the number with direction \(d\). For each plane orientation \(V\), the plane condition implies
\[
 \sum_{d\subset V}m_d\ge 6.
\]
For a fixed direction \(d\), nine orientations avoid \(d\) and every other direction is in three of those nine. Summing gives \(3(m-m_d)\ge54\), so \(m_d\le m-18\). The number \(Q\) of parallel pairs of omissions is \(\sum_d\binom{m_d}{2}\). Two distinct parallel lines determine a unique affine plane, so \(Q\) also equals the sum of local parallel-pair counts.

Let \(k_H\) be the number of omissions in plane \(H\). Each line belongs to four planes, so
\[
 \sum_H (k_H-2)=4m-78.
\]
In particular \(m\ge20\). If \(m\le21\), then at least \(39-(4m-78)\ge33\) planes have exactly two omissions, which must be parallel. But \(m_d\le3\) gives \(Q\le\sum_d m_d=m\le21\).

For \(m=22\), the upper bound \(m_d\le4\) gives \(Q\le31\). For \(m=23\), the upper bound \(m_d\le5\) gives \(Q\le43\). Each bound is obtained by filling the largest direction counts to capacity first, which follows by transferring one unit from a smaller positive count to a larger unsaturated count. In the \(m=23\) case, attaining 43 therefore requires the positive counts \(5,5,5,5,3\).

The omitted lines contribute \(3m\) point incidences. Each pair of intersecting omissions determines a unique plane. Balancing the incidence counts among 27 points minimizes the number of intersecting pairs. This gives \(I\ge51\) at \(m=22\), using 15 points of omitted degree 2 and 12 of degree 3, and \(I\ge57\) at \(m=23\), using 12 points of degree 2 and 15 of degree 3.

It remains to compare these global pair bounds with the local counts. For a plane with \(k\) omissions, the minimum possible number \(p(k)\) of parallel pairs is
\[
 \begin{array}{c|rrrrrrrrrrr}
 k&2&3&4&5&6&7&8&9&10&11&12\\
 \hline
 p(k)&1&0&0&1&2&3&4&6&8&10&12
 \end{array}
\]
For \(k=2\) this uses the plane condition. For every other \(k\), balance the \(k\) omissions across four parallel classes. The same plane has at most \(\binom{k}{2}-p(k)\) intersecting pairs.

The included verifier enumerates the integer partitions of \(4m-78\) into parts between 1 and 10. These are the possible positive values of \(k_H-2\), padded with zeros to 39 planes. Keep a partition when its sum of local parallel minima is at most the global upper bound for \(Q\) and its sum of local intersection maxima is at least the global lower bound for \(I\).

| \(m\) | Excess | Maximum \(Q\) | Minimum \(I\) | Surviving excess partitions |
|---:|---:|---:|---:|---|
| 22 | 10 | 31 | 51 | None |
| 23 | 14 | 43 | 57 | \((9,1,1,1,1,1)\) |

For the surviving partition, 33 planes have exactly two omissions and the plane with excess 9 has at least ten parallel pairs. Thus \(Q=43\). This forces five positive direction counts \(5,5,5,5,3\). These directions together give just \(5\cdot4=20\) incidences with the 13 plane orientations, so some orientation contains at most one positive direction. Its total omitted-line count is at most 5, contradicting the lower bound of 6. Hence \(m\ge24\).

## A sharp assignment for the local conditions

Fix an orientation \(U\) and its three affine translates. For each of the four directions \(d\subset U\), omit all \(d\)-lines in two of the three planes of orientation \(U\). Choose which plane to exclude for each direction with multiplicities \(2,1,1\). The three planes of orientation \(U\) then have omission counts \(6,9,9\), for 24 omissions overall.

Every plane of another orientation \(V\) meets the three planes of orientation \(U\) in three parallel lines of direction \(d=U\cap V\), one in each layer. Exactly two of them are omitted. This demonstrates that the two local conditions alone cannot increase the minimum above 24 in affine dimension three. The assignment also satisfies the additional local requirement that the omitted lines in a plane cannot all pass through a common point. Its real representability remains undecided here.

## Application to the characteristic-three witnesses

Restrict any injective five-free real labeling of \(\mathbb F_3^m\), \(m\ge3\), to each affine three-space. Each such restriction omits at least 24 lines. Every parameter line lies in the same number of affine three-spaces, giving a global loss fraction at least \(24/117=8/39\). If good lines form fraction \(f\), then the fraction of good lines lost is at least \(\max(0,[8/39-(1-f)]/f)\), or \(8/39-O(3^{-t})\) in the twelve-anchor construction.

The construction itself contains a completely good affine three-space as early as \(t=4\). In the explicit affine-plane example of the companion note, choose \(E\) of dimension three and \(w\) outside \(E\). Every line in \(\{(-w+c,w-c):c\in E\}\) passes the same goodness test. Conversely, in any completely good three-space, the second projection of its direction space must be injective, so \(t\ge3\); equality forces a point of second coordinate zero. Thus the minimum is \(t=4\). The fraction of completely good three-spaces is at least \(1-117(1-f)\) by averaging the number of bad lines.

Run the standalone certificate with `python verify.py`. It verifies both partition checks and all line-plane incidences in the sharp assignment.

## Direction counts in dimensions four and five

Additional integer restrictions come from the projective direction space. In affine dimension four, the 40 direction points form \(\mathrm{PG}(3,3)\). Its 40 projective planes each represent an orientation with three affine three-spaces. Thus each projective plane has omitted-direction weight at least \(3\cdot24=72\). Each direction belongs to 13 such planes. If the total omitted weight is \(M\), then \(13M\ge40\cdot72\) and \(M\ge222\).

A fixed direction point \(d\) belongs to 13 projective planes, and every other point belongs to four of those. Summing the plane inequalities gives
\[
 9w_d+4M\ge13\cdot72.
\]
At \(M=222\) every direction has \(w_d\ge6\), a contradiction. At \(M=223\) or 224 every direction has \(w_d\ge5\). Subtract 5 from every direction, leaving residual total \(R=23\) or 24 and each projective plane with residual weight at least \(72-13\cdot5=7\). Each projective line lies in four planes, which partition the points outside that line, so its residual weight \(\lambda\) satisfies \(R+3\lambda\ge28\) and \(\lambda\ge2\). Each projective point lies on 13 lines partitioning the other points, so its residual weight \(\rho\) satisfies \(R+12\rho\ge26\) and \(\rho\ge1\). This forces \(R\ge40\). Consequently every affine four-space has at least 225 omissions among 1,080 lines, giving \(5/24\) as a lower bound on the loss fraction in dimensions at least four.

In affine dimension five, the 121 direction points form \(\mathrm{PG}(4,3)\). Its 121 projective hyperplanes each represent an orientation with three affine four-spaces, so the direction weight of each hyperplane is at least \(3\cdot225=675\). Each direction lies in 40 hyperplanes, giving \(M\ge\lceil121\cdot675/40\rceil=2042\). Through a fixed direction point there are 40 hyperplanes, and each other point lies on 13 of those, so
\[
 27w_d+13M\ge40\cdot675.
\]
At \(M=2042,2043\), every direction has \(w_d\ge17\), forcing \(M\ge2057\). At \(M=2044,2045\), every direction has \(w_d\ge16\). Subtract 16 from every direction, giving \(R=108,109\) and each hyperplane residual weight at least \(675-40\cdot16=35\). A projective line is in 13 hyperplanes, and each point outside it lies in four of those. Each line's residual weight \(\lambda\) therefore satisfies \(9\lambda+4R\ge13\cdot35\), which implies \(\lambda\ge3\). Since \(R<121\), there is a zero-weight projective point. Its 40 projective lines partition the remaining points, forcing \(R\ge120\). Hence \(M\ge2046\) among 9,801 lines. Restricting to affine five-spaces yields loss fraction at least \(2046/9801=682/3267\) in dimensions at least five.

### Reusable integer bound

For affine dimension \(m\), set \(t=m-1\), the dimension of its projective direction space. A projective hyperplane then has direction weight at least three times the bound in affine dimension \(m-1\). For any candidate total \(M\), a lower bound \(b_s\) on the weight of every projective \(s\)-flat implies a lower bound on each projective \(r\)-flat for \(r<s\). Let
\[
 A={t-r\brack s-r}_3,\qquad B={t-r-1\brack s-r-1}_3,
\]
where the Gaussian binomial counts linear subspaces of the indicated dimension. Here \(A\) counts \(s\)-flats containing the given \(r\)-flat and \(B\) counts those containing any specified point outside it. If that \(r\)-flat has weight \(w\), then \((A-B)w+BM\ge A b_s\). Round \((A b_s-BM)/(A-B)\) up and maximize over larger \(s\) to get the bound \(b_r\). Reject the candidate \(M\) if a uniform bound \(b_r\) exceeds the global average \(M{t\brack r}_3/{t+1\brack r+1}_3\). Any candidate passing this test is only a lower bound for the next dimension.

The script `direction_bounds.py` applies this test iteratively starting at 24 omissions in affine dimension three. It obtains at least \(9{,}828{,}577{,}566\) omissions among \(47{,}071{,}500{,}840\) lines in affine dimension 12. Restricting to affine twelve-spaces gives a loss fraction of at least \(0.2088010237\) in all higher dimensions. Thus the characteristic-three source, with \(t\ge6\), loses at least this fraction minus \(O(3^{-t})\) of its good carriers.
