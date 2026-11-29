# Twenty-anchor cyclic double bases

For a strict improvement, 400/m <169/37; the integer lower bound is 88. The even-k extremal bound, m≤10²−10+1, gives upper bound 91.

## One parameterized test

In test.py set e(t)=r(t)−2 with r the restricted unordered sum count, b(t) the number of diagonal anchors, R(t)=4+2e(t)+b(t) the number of anchors carried into the set by reflection about t, S=190−2m, d(u) the ordered difference count, g(x)=(x−4)(x−5). The sum/difference energy identity, obtained by equating the energy of 4+2e+b to that of d, gives E=sum e(4e+4b−2) = 240−2J+sum_{u≠0} g(d(u)). J counts antipodal pairs and is zero at odd order. At even order the midpoint contributes g(2J), so B=E−240+2J−g(2J) is the budget for all other nonzero lags. At odd order B=E−240. In both cases each term in this budget is nonnegative.

The test enumerates all partitions of S into positive e≤8, the allowed diagonal counts (0 or 1 at odd order; at even order 0 on odd targets and at most 2 on even targets), and enforces R≤20. At even order enumerate the smaller parity-class size k and require total odd-target excess k(20−k)−m and a cap k−2 for each odd excess. Consider every possible J. Distinct centers s,t force d(s−t)≥L=R(s)+R(t)−20 by intersecting their reflected subsets within A; pairs (s−x,t−x) witness that many differences. If L>5 and 2g(L)>B, the lag must be the midpoint at even order and at odd order is impossible. Forced midpoint edges must satisfy L≤2J, proper parity difference, and form a matching. The following counts are signatures passing these necessary conditions; a signature records the smaller parity size (if applicable) and the multisets of (e,b) at positive-excess targets.

| m | max R=14 | 15 | 16 | 17 | 18 | 19 | 20 |
|---|---:|---:|---:|---:|---:|---:|---:|
| 88 | 3 | 2 | 17 | 4 | 42 | 51 | 211 |
| 89 | 0 | 0 | 0 | 0 | 0 | 0 | 8 |
| 90 | 0 | 0 | 0 | 0 | 0 | 0 | 7 |
| 91 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |

## Exclusions

At 91 the only signature is one (8,0). Translate to ten sign pairs centered at zero. Evaluating ordered sum counts at a primitive seventh root gives σ₂(x)=f(x)=x²−16 for the real character sum x; 2³≡1 mod 7. Any two distinct conjugates x,y reduce to k=20 mod 7 and their difference, iterated under f three times, would give 1≡40³≡6 mod 7 after cancellation since f(k)≡k. Thus x is a rational integer and x²−x−16=0, which is impossible as 65 is nonsquare.

At 89 the forced full reflection has no fixed anchors (the sole fixed point cannot occur since k is even). Center and scale a nonzero anchor to 1. verify89.cpp searches ten sign pairs, with one pair fixed. In 44 sign bins away from zero each count is the same at opposite targets. For each new representative x and previous y the two bins for x±y receive one count, with signs ignored. At completion there are 90 bin increments and a required minimum of 88, so a running total of max(count−2,0)>2 prunes a branch. All binomial(43,9)=563,921,995 completions are rejected.

At 90 the output patterns90.tsv forces full reflection. For parity split 7+13 the center is even; centering by translation gives t=0. Both fixed points 0,45 must occur: with neither, sign pairs would give even cardinality in both parity classes. For split 10+10 the center is odd; translate to t=1. There are no fixed points. verify90.cpp checks 708,930,508 and 3,190,187,286 candidates respectively. The zero- or one-centered searches keep counts of all targets and reject when noncenter surplus exceeds 3 or 2 respectively (S=10 minus central excess 7 or 8). Both return zero. A separate quotient verifier is [the modulo-9 check](independent/proj90.py).

## Reflection bounds at order 88

The three signatures with R=14 all have parity split 7+13, odd excess 3, and two even centers with (e,b)=(4,2). Translate by a diagonal anchor to place one such center at zero. The resulting set contains both 0 and 44, six further sign pairs, and six singleton orbits. There are 21 even pair orbits and 22 odd orbits. Fixing both central anchors, the number of candidate sets respecting just this center and parity is 44,995,979,685,888 (seven even anchors) or 99,259,424,022,528 (thirteen even anchors). Specifically sum binom(21,i)binom(22,6−i)binom(21−i,j)binom(16+i,6−j)2^6 over admissible i, with j=even−2−2i. The [parity and quotient argument](quotients/proof.md) excludes this whole parity split. These raw counts are for one normalized center; they are not a lower bound on any algorithm.

For R=20, full88.cpp normalizes to center 0 with zero or two fixed points (0,44), or center 1 with no fixed points. The noncenter surplus cap is 6 with no fixed anchors and 7 with two. For R=19 the unique maximal orbit shape is (7,1), split 7+13. Translate its included fixed anchor to zero; the singleton must be odd because both parity-class sizes are odd. The odd singleton can be scaled by a unit to 1 or 11 according as its gcd with 88 is 1 or 11. Then choose nine sign pairs, using three even and six odd or vice versa, from 21 available orbits of each parity. near88.cpp prunes when noncenter surplus exceeds seven. See full88.txt and near88.txt for counts.

Run python3 test.py from this directory. For each verifier compile with g++ -O3 -std=c++17 -Wall -Wextra -Werror NAME.cpp -o NAME, then execute ./NAME. Every verifier accounts combinatorially for pruned completions and asserts the total candidate count. Pair counts increment only for distinct anchors.

All five order-88 runs returned zero. The full-reflection counts, ordered as even center with no fixed anchors, odd center, and even center with both fixed anchors, were 1,917,334,783; 2,481,256,778; and 563,921,995. The near-reflection counts were 144,342,240 for each of the two singleton classes. This removes all 262 signatures at R≥19 and leaves 68 signatures at R=14 through 18 in the parameterized test.

## Completion at order 88

With full and nearly full reflections excluded, the only parity splits left are 7+13, 9+11 and 10+10. For 7+13 the total odd excess is 3. Projecting its three units modulo 11 gives just four cases under affine equivalence. After enforcing restricted coverage in the quotient, their counts of possible pairs of parity vectors are 0, 1, 33 and 17. The energy inequality excludes them all. [Proof and exact calculation](quotients/proof.md) and [independent 2-adic enumeration](independent/allq88.py).

A short [modulo-8 count](other-splits/proof.md) independently rules out all eight remaining profiles. Depending on the two odd excesses, 208, 64 or 808 vectors pass the odd-sum test, but all fall below 22 representations in some even class.

The remaining eight profiles have two distinct odd excess centers. Their excess pairs are (7,4), (7,5) or (6,6). Project modulo 22, indexed by parity and class modulo 11. Each parity vector has entries between zero and four. Normalize the two centers to classes 0,0 or 0,1 modulo 11. The cross-convolution is the constant 8 plus the two excesses at those classes. Inverting the cyclic convolution modulo 89 with an eleventh root of unity (2 in the verifier) determines the entire other parity vector. The implementation checks all 81,367 or 151,778 first vectors of the prescribed total, checks the recovered vector over the integers, and finally enforces the eight-representation floor at each even quotient target. None pass. [Exact C++ test](other-splits/mod22.cpp), [counts](other-splits/stats22.txt), and [independent calculation using the forced midpoint](independent/residual88.py).

Consequently every cyclic restricted double basis improving 169/37 has at least 21 anchors. For 21 anchors the counting range is 97 through 101. At order 101, the [extremal character test](../odd-extremal/theorem.md) with h=10, p=101 gives ℓ=50 and 42^50 ≡ −1 mod 101. The necessary square 8h−15=65 is impossible. This leaves orders 97 through 100 to investigate for 21 anchors. A constructive question is whether a different modular construction gives any explicit improvement on 169/37.
