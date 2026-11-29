# Exclusion for 19 anchors modulo 80

Let e(t)=r(t)-2 be the excess of restricted unordered representations above two, b(t) the number of anchors with 2a=t, J the number of antipodal anchor pairs, d(u) the ordered difference count, and g(x)=(x-4)(x-5). We have sum e=11, and R(t)=4+2e(t)+b(t) distinct anchors are carried back into A by reflection about t. The energy identity in [the general bound](../structure.md) gives

    B = sum e(t)(4e(t)+4b(t)-2) - 210 + 2J - g(2J)
      = sum_{u distinct from 0,40} g(d(u)) ≥ 0.

Here d(40)=2J. Since g(2J)-2J≥-4, the unadjusted sum on the left must be at least 206.

If k is the smaller parity class size, its product with the larger is k(19-k)≥80. Thus k is 7,8 or 9. Cross-parity pairs give total odd-target excess k(19-k)-80. For odd targets b=0 and e≤k-2. For even targets b∈{0,1,2} and R≤19 implies e≤7.

For distinct excess targets s,t, the two reflected anchor subsets intersect in at least L=R(s)+R(t)-19 anchors. Thus d(s-t)≥L, witnessed by the pairs (s-x,t-x) from these common anchors. If L>5 and 2g(L)>B, the difference s-t must equal 40, because any other nonzero difference would contribute at least 2g(L) from its two opposite lags. Such forced antipodal target pairs must have equal parity, satisfy L≤2J, and form a matching, since each target has just one antipode.

p80.py enumerates all partitions of the odd and even excesses, diagonal allocations obeying those bounds, and J from 0 through 9, retaining cases passing the matching and energy conditions. Only k=7 survives. The single even excess has e=7 and b=1. The odd excesses are either 1+1+1+1 or 2+2. Thus nine reflected pairs plus one fixed point cover A. Translate by minus the included fixed point so that A is symmetric about zero, contains zero, and omits the other fixed point 40. Negation preserves parity. The even class has odd size, so it must have seven members. The twelve odd anchors cannot all be divisible by five, since just eight odd residues are. Scaling one odd unit to 1 therefore normalizes the set to contain 0,±1, another three even sign pairs and another five odd sign pairs. There are 19 possible even sign pairs and 19 other odd sign pairs to choose from.

verify80.cpp enumerates these choices and counts all restricted pairs incrementally. Every candidate has zero-target excess exactly seven, so if any partial set already exceeds four total units of excess at nonzero targets it may be rejected. At a completed set, surplus at nonzero targets at most four guarantees coverage because total excess is eleven and because all 19 anchors give exactly nine zero pairs. The program checks this assertion and verifies that the number of rejected completions plus solutions equals binomial(19,3)binomial(19,5). All 11,267,532 choices are rejected.

Reproduce with python3 p80.py, then g++ -O3 -std=c++17 -Wall -Wextra -Werror verify80.cpp -o verify80 and ./verify80.
