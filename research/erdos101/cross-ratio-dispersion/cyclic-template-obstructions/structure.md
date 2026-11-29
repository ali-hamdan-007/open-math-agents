# An extremal bound for cyclic restricted double bases

Let A have k >= 7 elements in Z/m, m > 1. Suppose every target t has at least two unordered representations by distinct elements of A. Write e(t) for the number of such pairs minus two, b(t) for the number of a in A with 2a=t, d(u)=|A intersect (A+u)|, and S=sum_t e(t)=k(k-1)/2-2m.

Equating squared ordered sum and difference counts gives

    4 sum_t e(t)^2 + 4 sum_t b(t)e(t) - 2S
      = (k-4)(k-5) - 2J + sum_{u != 0}(d(u)-4)(d(u)-5),                 (1)

where J=0 for odd m and J counts the antipodal pairs of A if m is even. Indeed the ordered sum count is 4+2e+b, sum b=k, and sum b²=k+2J. The ordered difference counts satisfy d(0)=k and sum_{u!=0}(d(u)-4)=2S+4. Expanding both energies yields (1). The integer summands on the right are nonnegative. For even m, d(m/2)=2J, so its summand together with -2J is at least -4, since (2J-4)(2J-5)-2J=4(J-2)(J-3)-4.

Pairs of a fixed sum t are disjoint and avoid the b(t) diagonal anchors. Thus e(t)<=floor((k-b(t))/2)-2. Each summand on the left of (1) has the form e(t)(4e(t)+4b(t)-2).

- For odd k=2h+1 the multiplier is at most 2(k-4) for either parity of m. The lower bound on (1) gives S>=h-2 for odd m. For even m it gives S>=h-2-4/(2(k-4)), which still implies S>=h-2 by integrality and k>=7. Consequently m<=h²+1.
- For even k=2h and odd m the multiplier is at most 2(k-5), giving S>=h-2. For even m it is at most 2(k-3), giving S>=h-3-2/(2(k-3)). This first gives S>=h-3 by integrality. The parity S=h mod 2 then gives S>=h-2. Thus m<=h²-h+1, and even m satisfies m<=h²-h.

## Equality at odd modulus

For odd k=2h+1 and odd m=h²+1, equality requires every positive e(t) to saturate the multiplier bound and hence to have b(t)=1 and e(t)=h-2. As S=h-2 there is exactly one such t. Its h restricted pairs and its unique diagonal anchor cover all of A. Translating by the latter gives A=-A, with zero the unique possibly oversupplied target. Also d(u) is either 4 or 5 for all nonzero u.

For even k=2h>=10 and odd m=h²-h+1, equality allows positive e(t)=h-2 with b(t)=0 or e(t)=h-3 with b(t)=1. Since 2(h-3)>h-2, exactly one target has positive excess, with b(t)=0. Its h pairs cover A, and after translating by t/2 the set is symmetric and excludes 0. At k=8, (1) permits the additional pattern of two targets each with e(t)=b(t)=1.

In particular any hypothetical 17-element restricted double basis in Z/65 would give, after translation, a symmetric 17-element template with every nonzero residue having exactly two restricted pairs. The order-13 quotient argument in [the order-13 calculation](../cyclic-37/reversible.md) then excludes it. The same reduction extends that note's congruence obstruction to all odd extremizers on the stated progressions.

For a numerical baseline, k=13 and m=37 is attained by 0 together with the nonzero cubes modulo 37. Its ratio 169/37 remains the known constructive budget in this search.

## Even modulus with odd k

Suppose k=2h+1>=13 and m=h²+1 is even. Then h is odd, S=h-2>=5, and the sum of multiplier defects on the left of (1) is at most 4. A positive e(t) with zero defect must satisfy (b(t),e(t))=(1,S) or (2,S-1). A positive e(t) with nonzero defect costs at least 4e(t). If (2,S-1) occurs, the one remaining unit of excess has multiplier defect at least 4(S-2)>4, since b<=2. If no zero defect occurs the loss is at least 4S>4. Thus (1,S) occurs and A can again be translated to a symmetric set with unique exceptional sum 0. The signed difference of the numbers of even and odd anchors, denoted x, satisfies x²=4h-3. To see this, evaluate the ordered sum count 4+ b(t) + (2h-4)1_{t=0} against the order-two character. Every doubled anchor contributes +1, giving x²=k+2h-4. In particular h=(v²+3)/4 for some odd integer v.

## A cyclotomic test at odd modulus

For either equality case at odd m with k>=10, center the resulting symmetric set and put h=floor(k/2). For any prime p dividing m, let x be its character sum at a primitive p-th root of unity and let l be the smallest positive integer with 2^l congruent to +1 or -1 modulo p. In the ring of cyclotomic integers, x reduces to k under the map sending the root of unity to 1 in F_p. The sum-count identity gives sigma_2(x)=f(x), where f(X)=X²-(2h-4). Thus f^l(x)=x by symmetry. Also f(k)=k modulo p, since f(k)-k=4m in both equality cases.

If (2k)^l is not 1 modulo p, all Galois conjugates of x coincide. Indeed any conjugate y has the same period and reduces to k. If x differs from y, iterate f(u)-f(v)=(u-v)(u+v) l times and cancel x-y to get 1=product_{i=0}^{l-1}(f^i(x)+f^i(y)). Reducing modulo p contradicts (2k)^l != 1. Therefore x is a rational integer and f(x)=x, forcing (2x-1)²=8h-15. If this discriminant is square, a root congruent to k modulo p must produce nonnegative integral projected counts. Fourier inversion gives (k+(p-1)x)/p above residue 0 and (k-x)/p above each nonzero residue.

This rules out the maximal (k,m)=(14,43),(16,57),(18,73). For these, take (p,l)=(43,7),(19,9),(73,9), respectively. The corresponding (2k)^l mod p are 7,18,72. The discriminants for m=43 and m=73 are 41 and 57. For m=57 the only root congruent to k modulo 19 is -3, producing projected count -2 over zero.

## Exclusion of (k,m)=(15,50)

The even-modulus equality test centers A so that 0 belongs to A and 25 does not. The order-two equation gives |x|=5. The number of even anchors is odd because 0 is their only fixed point under negation, so there are five even anchors and ten odd anchors.

Write the even anchors as 2E and the odd ones as 25+2O, with E,O subsets of Z/25. Every odd target has exactly two pairs, so the ordered cross-convolution 1_E*1_O is identically 2. The product of their mask polynomials vanishes at a primitive 25th root, so one of the masks vanishes there. A mask of degree at most 24 vanishing there is divisible by 1+X^5+X^10+X^15+X^20. Its coefficients are therefore constant on the fibers of reduction modulo 5. The corresponding set is a union of full fibers.

If O is a union of two full fibers, O+O is supported on at most three quotient residues. Ten even targets over the two remaining residues must receive both restricted pairs from E, which only has ten pairs in total. If E is one full fiber, the cross-convolution projected modulo 5 forces O to have exactly two elements in each fiber. Outside the one quotient residue reached by E+E, the restricted O-pairs in each quotient residue number 2*4+1=9, because there are two distinct-row pairs and one diagonal row. The five even targets over any such residue require ten pairs. Both cases are impossible.

## Exclusion of (k,m)=(17,64) by a finite reflection search

Here S=8. The left side of (1) is at least 152. Let n0,n1 count even and odd anchors and let So be the excess over odd targets. Cross-parity pairs give So=n0*n1-64, so the unordered size splits are 8+9, 7+10, 6+11. Odd targets have no diagonal anchors and each has excess at most min(n0,n1)-2.

- For 8+9 the odd excess is 8 with each term at most 6. The maximal energy contribution comes from 6+2 and equals 144, short of 152.
- For 7+10 the odd excess is 6 with each term at most 5, for odd contribution at most 92. The even excess is 2, for even contribution at most 28 because b<=2, again insufficient.
- For 6+11 the odd excess is 2 and contributes at most 12. The even excess is 6. If all its terms are at most 4, their contribution is at most 116 (use 4+2 with b<=2). If one term is 6, it must have b=1: b=0 falls short even with the odd contribution, and b=2 cannot leave enough anchors to pair. That target yields a full reflection because its eight pairs and one diagonal anchor use all 17 anchors. In the remaining pattern the even excess is 5+1. Reaching 152 requires b=2 at both even excess targets, and all odd excess 2 at one odd target. Both fixed points and the seven pairs at the higher-excess even target form a symmetric subset of size 16. Center it by translating one fixed point to 0, so the other becomes 32.

In the last pattern write v for the even target with excess 1 and w for the odd target with excess 2. The order-four character sum z is a Gaussian integer. Its square is x+10+2i^v+4i^w, where x=n0-n1 is plus or minus 5. Its imaginary part has absolute value 4, giving real part either 3 or -3. The displayed formula has real part at least 3, and equality forces x=-5. Thus the odd class is the larger one. The unpaired singleton in the reflection is odd because the fixed points 0 and 32 are even and all reflected pairs preserve parity. Multiply by an odd unit to put that singleton at 1.

The C++ verifier reflections.cpp checks the two centered families. Full reflection leaves 7,888,725 candidates, obtained by choosing eight of the 31 two-element orbits plus 0. The reflection with singleton 1 leaves 2,035,800 candidates, obtained by choosing seven of the 30 two-element orbits outside {1,63} plus {0,32,1}. Both searches find zero solutions. The pruning counts every rejected candidate by its number of possible completions and only prunes if the total remaining pairs cannot fill the remaining deficits. The certainty of these exclusions therefore relies on the finite verifier as well as the proved reduction.

The counting bound and its parity refinements rule out an improvement over 169/37 with k<=13. The subsequent candidate pairs are (14,43),(15,50),(16,57),(17,64),(17,65), all excluded above. A strictly better finite cyclic template consequently requires k>=18. At k=18 the unresolved orders in this work are 71 and 72, with 73 excluded above.

Reproduce with `python3 verify.py`, then `c++ -O2 -std=c++17 reflections.cpp -o /tmp/cyclic-reflections` and `/tmp/cyclic-reflections | diff - reflections.tsv`. Columns give anchor count, order, total candidates, candidates pruned, leaves tested and solutions. The near-reflection family is marked separately.

An independent C++20 [bit-rotation verifier](independent64.cpp) tests every candidate in both order-64 families without pruning. It found zero for both families.
