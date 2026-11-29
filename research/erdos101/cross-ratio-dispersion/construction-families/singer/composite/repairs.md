# Almost all reflected perfect difference sets need linearly many extra anchors

Let q be a prime power, h=q+1, v=q²+q+1, and D a cyclic perfect difference set of size h in Z/v. Fix a shift s and consider A_s=D∪(s−D); its halves may intersect. Write T for the set of unordered restricted sums of D, n=|T|=(v−1)/2, and C_s=|T∩(2s−T)|. Differences are unique, hence unordered sums from D, including the diagonal, are unique. In particular T has the stated size.

**Finite criterion.** If adding r new anchors to A_s gives two restricted unordered pairs at every residue, then

    C_s ≤ B(r) = rh + rh²/v + √(r q h(1−h/v)) + r(r−1)/2.

Consequently whenever B(r)<μ=n²/v, the number of shifts repairable by at most r additions is at most

    v [(q+√q)/2]² (n/v)(1−n/v) / (μ−B(r))².

Both bounds hold also for intersecting halves.

**Counting the original holes.** Let U_s be the complement of T∪(2s−T), omitting s if it belongs to the complement. It has at least C_s elements, since the complement has v−2n+C_s=1+C_s elements. At each target of U_s the two original halves have no internal representation. Outside s, a cross representation is determined by an ordered difference between distinct elements of D, hence there is at most one. Each target in U_s therefore needs at least one new pair. This reasoning upper-bounds the number of original pairs even if the halves intersect.

**What an added anchor can cover.** For x outside A_s, let e(x)=|{b∈D:2b−x∈D}|. For each b∈D the nonzero difference x−b has a unique representation c−d with c,d∈D. In the resulting identities x+d=b+c, the e(x) solutions with b=c are diagonal. Each restricted sum counted by (x+D)∩T occurs twice among the remaining identities by interchanging b and c, since the unordered sum is unique. Thus

    |(x+D)∩T|=(h−e(x))/2.

Apply the same result after reflection to sum x with s−D, using the outside anchor s−x and the forbidden set 2s−T. Pairs of x with either half therefore reach at most h+[e(x)+e(s−x)]/2 targets of U_s.

The mean of e is h²/v. Since e counts 2D−D and all nonprincipal character sums of D and of 2D have squared modulus q, Parseval gives

    ∑_x (e(x)−h²/v)² = (v−1)q²/v = qh(1−h/v).

Here doubling is a bijection as v is odd. Cauchy–Schwarz bounds the sum of e over any r new anchors by rh²/v+√(r qh(1−h/v)), and likewise for the reflected anchors. Adding the at most r(r−1)/2 new-new pairs proves the finite criterion.

**Variation over shifts.** The Fourier transform of 1_T at a nonprincipal character is (z²−z₂)/2, where z and z₂ are the sums of D at that character and its square. Both have absolute value √q. Hence the modulus is at most (q+√q)/2. As 2s ranges over all residues, C_s=(1_T*1_T)(2s) has mean μ. Parseval and the preceding Fourier bound yield

    (1/v)∑_s (C_s−μ)² ≤ [(q+√q)/2]² (n/v)(1−n/v).

Every repairable shift contributes at least (μ−B(r))² to the squared deviations when μ>B(r), proving the shift bound.

**Asymptotic consequence.** Fix 0≤c<√(3/2)−1≈0.224745 and r=⌊cq⌋. Put δ=1/4−c−c²/2>0. Then μ/q²→1/4, B(r)/q²→c+c²/2, and the limsup of the number of shifts repairable with r anchors is at most 1/(16δ²). Thus for every ε>0 all but O_ε(1) shifts need more than (√(3/2)−1−ε)q extra anchors, up to integer rounding. The hypotheses allow every cyclic perfect difference set with these parameters; the constant is uniform in D.

**Benchmark 169/37.** The overlap of D and s−D is at most two by uniqueness of unordered sums; hence |A_s|≥2q. A strict improvement over 169/37 using a repaired union requires at most floor(√(169v/37))−2q extra elements. This is (13/√37−2)q+O(1)≈0.13719q. Inserting this bound into the finite criterion gives limsup at most 1/[16(1/4−c−c²/2)²]<6 at c=13/√37−2. Thus for all sufficiently large q, for each D, **at most five of the v shifts** could improve that benchmark after arbitrary additions within budget. This does not decide whether any of those exceptional shifts are repairable.

For an explicit sufficient threshold take Q=10⁶ and q≥Q. With c=13/√37−2 and t=c+3/Q, the budget gives r/q≤t since √v<q+1. Now μ/q²≥1/4 and

    B(r)/q² ≤ t(1+1/Q) + t(1+1/Q)/Q + (1+1/Q)√(t/Q) + t²/2 < 0.147.

Indeed h²/v≤1+1/q and √(qh)≤h. The numerator in the shift bound divided by q⁴ is at most (1+2/Q)(1+1/√Q)²/16 < 0.0627. Thus the number of exceptional shifts is at most 0.0627/(0.25−0.147)²<6 for every q≥10⁶.

**Locating exceptions for the classical Singer set.** Take the trace-zero Singer set in coordinates where multiplication of every exponent by L fixes D (q=L^a). Indeed Frobenius preserves the relative trace-zero condition. Multiplication by L then sends A_s to A_{Ls} and preserves both the budget and repairability. For q≥10⁶ the orbit of a budget-repairable s can therefore have at most five elements. In terms of its additive order d=v/gcd(s,v), there must be some 1≤j≤5 with d|L^j−1. This restricts all possible shifts to the union of five explicit subgroups. At prime v with ord_v(L)>5 only s=0 remains. For a translated Singer set D'=uD+b, with u a unit, apply the criterion to s' = u⁻¹(s−2b); in particular the unique possible shift in the prime-order case becomes 2b.
