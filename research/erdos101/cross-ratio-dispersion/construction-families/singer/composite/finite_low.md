# Exact repair checks through order 64

For every prime power q≤64, no classical trace-zero Singer difference set D has a shift s for which D∪(s−D) can be completed to a restricted unordered double basis with squared size divided by v=q²+q+1 strictly less than 169/37.

Set K=⌊√⌊(169v−1)/37⌋⌋. If binom(K,2)<2v, every K-point set has too few unordered restricted pairs. Otherwise, for a shift s, put A=D∪(s−D) and use budget r=K−|A|. Compute all original restricted representation counts R_A(t) and let δ(t)=max(0,2−R_A(t)). For x outside A, the pairs of x with A can reduce the original deficit by at most |(x+A)∩{t:δ(t)>0}|. Sort these scores in descending order and let G_r be the sum of the first r. The remaining deficit for any repair within budget is at least

    Σ_t δ(t) − G_r − binom(r,2).

The last term counts all new-new pairs, even those that do not reduce the deficit. All finite bounds were strictly positive. The table gives the least such lower bound across feasible shifts for each q.

| q | v | K | Remaining-deficit lower bound |
| --: | --: | --: | --: |
| 2 | 7 | 5 | Pair count |
| 3 | 13 | 7 | Pair count |
| 4 | 21 | 9 | Pair count |
| 5 | 31 | 11 | Pair count |
| 7 | 57 | 16 | 7 |
| 8 | 73 | 18 | 9 |
| 9 | 91 | 20 | 11 |
| 11 | 133 | 24 | 23 |
| 13 | 183 | 28 | 35 |
| 16 | 273 | 35 | 34 |
| 17 | 307 | 37 | 45 |
| 19 | 381 | 41 | 57 |
| 23 | 553 | 50 | 76 |
| 25 | 651 | 54 | 96 |
| 27 | 757 | 58 | 126 |
| 29 | 871 | 63 | 113 |
| 31 | 993 | 67 | 138 |
| 32 | 1057 | 69 | 158 |
| 37 | 1407 | 80 | 195 |
| 41 | 1723 | 88 | 261 |
| 43 | 1893 | 92 | 303 |
| 47 | 2257 | 101 | 335 |
| 49 | 2451 | 105 | 380 |
| 53 | 2863 | 114 | 424 |
| 59 | 3541 | 127 | 512 |
| 61 | 3783 | 131 | 559 |
| 64 | 4161 | 137 | 639 |

Run `python finite_low.py` with Python 3 to reproduce the certificate. It constructs the trace-zero field set and verifies all perfect differences. The primitive polynomial is verified by checking that its residue class X has exact order q³−1. In the quotient algebra of cardinality q³ this implies that every nonzero element is a unit, so it is a field. The printed polynomial lists the coefficients from constant term upward, with leading coefficient one implicit.

Both counting convolutions are exact. The indicator polynomials are packed as large integers in a radix greater than the upper bound on each integer coefficient, so multiplication produces no carries between coefficients. Folding the ordinary convolution modulo the cyclic length gives the counts. The default checks one representative per Frobenius orbit s↦p s because multiplication by p fixes the trace-zero set and simply relabels sums and candidate repairs. Run `python finite_low.py --all-shifts` to check every individual shift directly.

The point-count argument in bidegree.md treats all q≥113. The intervening orders are 67, 71, 73, 79, 81, 83, 89, 97, 101, 103 and 109. Separate exact checks in finite_high.txt exclude those orders.
