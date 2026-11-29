# Exclusion of (18,71)

Write r(t) for the number of restricted unordered representations, e(t)=r(t)-2 and b(t)=1 when t/2 belongs to A, zero otherwise. If A is a basis then all excesses are nonnegative with sum 11. Put R(t)=|A∩(t-A)|=4+2e(t)+b(t), d(u)=|A∩(A+u)| and g(x)=(x-4)(x-5). Equating the squared ordered sum and difference counts (both count additive quadruples), and using sum b=18, sum d=324, d(0)=18 gives

    sum_{u ≠ 0} g(d(u)) = 4 sum_t e(t)(e(t)+b(t)) - 204.

Every term on the left is nonnegative. For distinct centers s,t, the subsets of A whose reflections about s and t respectively belong to A have intersection of size at least L=R(s)+R(t)-18. Each common anchor x gives a distinct ordered pair (s-x,t-x) with difference s-t. Consequently d(±(s-t))≥L. These are two different nonzero lags, so the left side is at least 2g(L) when L>5.

Enumerate positive excesses as integer partitions of 11 into parts 1 through 7 (since R≤18) and their binary diagonal bits. Discard if any R>18, the energy right side is negative, or any two centers violate the bound just proved. The independent short enumeration in patterns.py prints every surviving case. Each contains a 7, except for (1,1,1,1,1,6) with every diagonal bit equal to 1. A center of excess 7 gives nine disjoint reflected pairs. A center of excess 6 with its diagonal bit set gives eight pairs, the fixed point, and one singleton.

Translate the distinguished center to 0 (translate each anchor by minus half the original center). In the nine-pair case scale one nonzero anchor to 1, forcing -1 to occur. In the other case scale the single unmatched anchor to 1, forcing -1 to be absent, while 0 occurs. Primality ensures both scalings exist. In either case choose eight reflected pairs from {±i : 2≤i≤35}, in addition to the two fixed starting anchors. This covers all possibilities.

verify.cpp recursively enumerates both families. At a partial set with n anchors, let D be the sum of remaining deficits max(0,2-r(t)). There are P=153-binomial(n,2) new pairs, of which exactly (or at least) q=(18-n)/2 sum to zero from the new reflected orbits. Hence if D+q-min(q,max(0,2-r(0)))>P one may prune. All other nodes are extended or checked exactly. Each pruned node is counted with its binomial number of completions, and the coverage assertion checks this count plus visited leaves equals binomial(34,8).

Run python3 patterns.py, then compile with g++ -O3 -std=c++17 verify.cpp -o verify and run ./verify. Columns are second fixed starting anchor (first is 1), total combinations, pruned combinations, checked leaves, and solutions.
