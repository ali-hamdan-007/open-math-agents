# Repairs to reflected Singer difference sets

For each q in the table, form an explicit Singer difference set D of size q+1 in Z/v, v=q²+q+1. For every s put A=D∪(s−D). Let K be the largest integer with 37 K²<169v. Use r=K−|A|, thereby including shifts giving overlaps of either one or two anchors. At every t let d(t)=max(0,2−R_A(t)), where R_A(t) counts unordered restricted pairs, and put U={t:d(t)>0}. Adjoining an anchor x can supply at most |(x+A)∩U| units of original deficit from pairs with A. For any r added anchors, the sum of the r largest such scores over x outside A and binom(r,2) upper-bounds all deficit units recovered. The numerical lower bound below is the sum of original deficits minus this upper bound, minimized over shifts.

| q | v | K | Lower bound on deficit remaining |
|---:|---:|---:|---:|
| 16 | 273 | 35 | 34 |
| 17 | 307 | 37 | 45 |
| 19 | 381 | 41 | 57 |
| 23 | 553 | 50 | 76 |

The accompanying repair.py constructs D by taking exponents of trace-zero elements in a finite field and verifies all v−1 differences directly. A simultaneous translation or multiplication by a unit gives equivalent tests, so the conclusion includes all affine copies of the given D. The enumeration certifies these families only.
