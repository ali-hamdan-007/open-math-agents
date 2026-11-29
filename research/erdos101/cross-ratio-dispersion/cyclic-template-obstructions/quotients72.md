# Exclusion at 18 anchors and order 72

This is a finite exclusion via projected integer constraints, followed by an exhaustive reflection search. Use e, b, d, J and the energy identity (1) from structure.md. Here S=9 and the right side of (1) is 182-2J+sum g(d(u)), where g(x)=(x-4)(x-5).

For q=8 or 9, let a(i) count the anchors in residue i modulo q, and let v=72/q. A quotient target t has total excess
  E(t)=(sum_i a(i)a(t-i)-sum_{2i=t} a(i))/2-2v.
Every E(t) is nonnegative. At an actual target above t, choose the diagonal-anchor allocation beta(i) in each fiber. The anchors remaining for restricted pairs are a(i)-beta(i). The pair count is at most the sum of min(a(i),a(t-i)) over distinct unordered pairs of fibers, plus floor((a(i)-beta(i))/2) for each self-paired fiber. The beta allocation never enters an off-diagonal fiber. Subtract two for the excess cap. To bound the whole left side of (1) from one quotient, ignore the beta restrictions on the cap, bound b by min(2,sum_{2i=t} a(i)), and concentrate the excess into as many cap-sized parts as possible with one remainder. The quadratic summand with fixed diagonal bound is convex, so this gives an upper bound.

Projected ordered differences above t sum to D(t)=sum_i a(i)a(i-t). Reserve d(0)=18 and d(36)=2J in their respective fibers. For each remaining fiber with total s and length n, its sum of g is bounded below by n-r copies of g(floor(s/n)) and r copies of g(ceil(s/n)), where r=s mod n. This follows by balancing the integer entries in the convex quadratic. Add the exact midpoint term g(2J). Test each 0<=J<=9 against the upper bound and retain quotient profiles with at least one possible J. Both profiles can independently be translated to put a maximal entry in residue zero, because the CRT allows those translations simultaneously. The enumeration retains 17 profiles mod 8 and 6 mod 9.

The second stage enumerates every nonnegative integer array with row sums E mod 8 and column sums E mod 9. An entry is an exact excess e in a unique target modulo 72 by CRT. For each positive entry it considers every subset of the actual diagonal candidates, namely no candidates for an odd target, and its two preimages under doubling for an even target. It applies the two projected pair caps with the selected allocations, and checks that the diagonal anchors fit within both profiles. It compares the now exactly known energy left side against both projected lower bounds at every still-possible J. Every true basis passes all these tests.

If e=7 somewhere, its nine disjoint pairs give full reflection about that target. If e=6 with b=2, its eight pairs and two diagonal anchors also give full reflection. With both cases excluded, q72.py finds no feasible simultaneous profiles. This constrains every true basis to be invariant under some reflection x↦t−x.

A translation normalizes t to 0 or 1, depending on its parity. For t=0, either both fixed points 0 and 36 occur or neither occurs, since all nonfixed orbits have size two and the anchor count is even. For t=1 there are no fixed points. reflections72.cpp enumerates all three sets of possibilities, pruning only when the number of remaining pairs is too small to fill the existing deficits.

| Target t | Fixed anchors | Candidate sets | Solutions |
|---:|---:|---:|---:|
| 0 | 0 | 70,607,460 | 0 |
| 0 | 2 | 23,535,820 | 0 |
| 1 | 0 | 94,143,280 | 0 |

Reproduce with python q72.py and g++ -std=c++17 -O2 -Wall -Wextra -Werror reflections72.cpp -o reflections72, then ./reflections72.
