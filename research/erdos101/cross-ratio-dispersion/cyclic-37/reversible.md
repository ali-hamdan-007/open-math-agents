# Obstructions to symmetric cyclic double-sum templates

Assume M>1 is odd, B=−B in Z/M has size 2h+1, and every nonzero residue has exactly two unordered representations as a sum of two distinct elements of B. Symmetry gives 0 in B and precisely h restricted zero pairs. Counting all pairs gives M=h²+1, so h is even. These conclusions concern symmetric, exactly covered finite templates.

Let U be the constant 1 function, δ the identity point mass, and 2B the set of doubles. Ordered convolution satisfies
  1_B * 1_B = 4U + 1_(2B) + (2h−4)δ.
The diagonal contributes 1_(2B); the 2h off-diagonal ordered zero pairs explain the correction. For a nontrivial character χ put x=sum_{b in B} χ(b). The sum is real by symmetry. The automorphism σ₂ on its cyclotomic field sending a root of unity to its square satisfies σ₂(x)=f(x)=x²−(2h−4).

## Quotient of order five

Suppose 5 divides h²+1. Take χ of order five. The real cyclotomic field is Q(√5), with σ₂ its nonidentity automorphism. Put y=σ₂(x). Then x²−y²=y−x, so either x=y or x+y=−1. In the first case x is a rational algebraic integer and (2x−1)²=8h−15. In the second case, provided x differs from y, x solves X²+X+5−2h=0, with discriminant 8h−19. Since x generates Q(√5), this discriminant is 5v² for some integer v (remove rational square factors, then use that 5 is squarefree). Either 8h−15 is a square or 8h−19 is five times a square.

If h=1 mod 3, the first candidate equals 2 mod 3, and the second equals 1 mod 3 whereas five times a square is 0 or 2. Thus all h=22 or 28 mod 30 are impossible. A quotient of order three cannot arise since h²+1 is always 1 or 2 mod 3.

## Nonexistence at h=8 and M=65

For a character of order 13, x belongs to the ring Z[ζ₁₃]. Reduction ζ₁₃↦1 modulo 13 is well-defined since Φ₁₃(1)=13, and sends x to |B|=17=4 mod 13. Now f(X)=X²−12 fixes 4. Since 2⁶=−1 mod 13 and x is real, f⁶(x)=x. If x differs from 4, cancellation in f(u)−4=(u−4)(u+4) gives
  1 = product over i=0,...,5 of (fⁱ(x)+4).
Reducing mod 13 yields 1=8⁶=−1, impossible. Hence all order-13 character sums are 4.

Project B to Z/13 counting multiplicities. Fourier inversion gives multiplicity (17+12·4)/13=5 at 0, and (17−4)/13=1 at every nonzero residue. In CRT coordinates Z/13 × Z/5, B consists of the full kernel and the graph of an odd function F:(Z/13)∖{0}→Z/5.

Fix a nonzero r mod 13. One kernel point plus the graph point over r already represents every group element (r,t) once. The remaining representations must use two graph points. Their first-coordinate pairs are the five unordered pairs {u,r−u} that exclude 0, r and r/2. Each of the five second-coordinate sums must occur once. Their sum is 0 mod 5. Oddness also gives sum of F over all nonzero residues equal to 0. Comparing shows F(r)+F(r/2)=0 for every nonzero r. Hence F(2u)=−F(u), so F(−u)=F(2⁶u)=F(u). Oddness forces F identically zero, which cannot give five different second-coordinate sums. This excludes all symmetric templates at M=65.

The argument applies to translates of a symmetric template after recentering if the exceptional target also translates accordingly. Arbitrary asymmetric templates at M=65 and the existence of higher exact templates outside the obstructed progressions remain open here.
