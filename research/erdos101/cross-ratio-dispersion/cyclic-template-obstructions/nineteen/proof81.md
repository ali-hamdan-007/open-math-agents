# Order 81 with 19 anchors

Here S=171-162=9. Write e(t)=r(t)-2, b(t)=1 when t/2 is an anchor and zero otherwise, R(t)=4+2e(t)+b(t), and d(u)=|A∩(A+u)|. The ordered sum and difference energy identity gives

    sum_{u ≠ 0} (d(u)-4)(d(u)-5) = 4 sum_t e(t)(e(t)+b(t))-228.

For two distinct excess centers s,t, at least R(s)+R(t)-19 anchors x have both s-x and t-x in A. Thus d(±(t-s))≥L=R(s)+R(t)-19. The two lags are distinct since 81 is odd. Every difference term in the energy identity is nonnegative, so when L>5 its left side is at least 2(L-4)(L-5). Also R(t)≤19.

patterns81.py enumerates all partitions of 9 into parts 1 through 7 and every binary diagonal allocation. It tests those inequalities and nonnegativity of the energy. Only e=(1,1,7) survives, with b=(0,0,1) or (1,1,1). Nine pairs and a fixed point at the center of excess 7 use all anchors. Translating by minus half that target makes A={0,±a1,...,±a9}. The order-three quotient implies at least one a_i is a unit, since a set entirely divisible by three cannot cover 1. Scale a unit to 1.

There are 40 possible nonzero sign classes represented by integers 1 through 40. Use a bin for each, recording the number of restricted representations of either target in that class, which are equal by symmetry. When extending the current list by x, the two pairs with zero increment bin x once. For every previous y, the new pairs increment the bins for x+y and x-y once each, reducing modulo 81 and identifying signs. The single pair with sum zero is irrelevant. Thus at completion the 40 bins have 9+2·binomial(9,2)=81 entries in total, while at least 80 are required. Once sum max(count-2,0)>1, no extension can achieve completeness. Conversely a completed list with surplus at most 1 must have all bins filled at least twice.

verify81.cpp enumerates all choices of eight remaining sign classes in increasing order, pruning by this surplus criterion, and counts the number of completions of each pruned node combinatorially. It checks that the coverage count equals binomial(39,8)=61,523,748. All were pruned; no admissible set exists. Reproduce with python3 patterns81.py and g++ -O3 -std=c++17 verify81.cpp -o verify81 followed by ./verify81.
