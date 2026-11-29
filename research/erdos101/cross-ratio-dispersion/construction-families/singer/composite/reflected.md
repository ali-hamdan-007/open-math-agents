# Reflected perfect difference sets at composite orders

Let q be a prime power, v=q²+q+1, and D a cyclic perfect difference set of size q+1 in Z/v. Thus its ordered nonzero differences enumerate the nonzero residues exactly once. Call A a restricted double basis when every residue has at least two unordered representations as a sum of distinct members of A.

**Theorem.** No reflection union A=D∪(s−D) is a restricted double basis when q is a square prime power, when q=2^a with a≥2, or when q≡8 or 64 modulo 73. The exclusion at q=4 uses the small exhaustive check below. At q=2 the reflection construction succeeds.

### Character identities

Write h=q+1. Intersecting halves would leave at most 2q+1 anchors, whose binomial pair count q(2q+1) is less than 2v. Center disjoint halves by subtracting s/2, obtaining E and −E. Each nonzero target has just one cross pair by perfect differences. The h(h−1)=v−1 internal pairs must therefore hit each nonzero residue once and zero never.

For a prime p|v and a character of order p, let z be its sum on E, let z₂ be its sum on E after squaring the character, and set x=z+z̄. Perfect differences give zz̄=q. Evaluating the internal pairs and doubling gives

    z²+z̄²−z₂−z̄₂ = −2.

Consequently σ₂(x)=f(x), where σ₂ squares the primitive p-th root and f(X)=X²−2q+2.

### Every square prime power

Write q=r², r=L^a, and choose any prime p|r²−r+1, a factor of v. Then r³≡−1 modulo p and p≠L. In O=Z[ζ_p] the quotient O/LO is reduced, as Φ_p divides the square-free polynomial X^p−1 over F_L. On this quotient conjugation is the L^(3a)-power map, since both send ζ_p to its inverse and fix F_L. Whenever w in O satisfies ww̄∈LO, the residue of w has (1+L^(3a))-th power zero, hence is zero. Apply this to w=z/L^j for j=0,...,a−1 in turn: ww̄=L^(2a−2j). This proves z∈rO, hence also z₂∈rO by Galois symmetry. The internal-pair equation now gives 2∈rO, impossible for r>2 because the rational algebraic integer 2/r must be an integer.

For r=2 the companion script enumerates all five-element subsets containing zero modulo 21. Translation to contain zero preserves the property with an adjusted reflection parameter. Exactly 10 of the 4845 subsets are perfect; they give 60 disjoint reflected unions counted with their parameters, none a double basis.

### Rational character sums

Let k=2h. If 2^l≡1 mod p and (2k)^l≠1 mod p, then x is rational. Indeed every conjugate y of x is fixed by f^l and reduces to k modulo (1−ζ_p), as does x. If x≠y, iterating f(u)−f(v)=(u−v)(u+v) and cancelling x−y yields

    1 = product over 0≤i<l of [f^i(x)+f^i(y)].

All iterates reduce to k, since f(k)−k=4v. Reduction now contradicts the hypothesis. In particular x is an integer, σ₂(x)=x, and (2x−1)²=8q−7.

For q=2^a with a odd and a≥3, every p|v differs from 3. The order l of 2 divides 3a and is odd, since q³≡1 mod p. The element h≡−q² has order six as q has order three. Thus (2k)^l=(4h)^l=h^l≠1, giving an integer square 8q−7. But 8q is a square at least 64, and the immediately preceding square is smaller than 8q−7. Even exponents were covered above. For q=2 take D={0,1,3}, s=5 mod 7.

For q≡8 or 64 modulo 73, q has order three and 2 has order nine modulo 73. Once again h≡−q² has order six and (4h)^9=−1. Therefore x is an integer. The polynomial T²−xT+q has z as a root. Its discriminant x²−4q=x−2q−2 is negative, since |x|≤2√q. Thus z generates an imaginary quadratic subfield of Q(ζ₇₃). This is impossible: the cyclic group (Z/73)* has one subgroup of index two, and −1 belongs to this subgroup of squares, so complex conjugation fixes the unique quadratic subfield. In particular all prime powers 137^(3j+1), j≥0, are excluded.

### Comparison with the rational character test alone

At the prime q=27967, v=3·7·31·73·109·151 and 8q−7=473². Even enforcing the previous necessary rational projection counts at every prime divisor produces no contradiction. For the six primes in the displayed order choose x=−236,237,−236,237,237,−236. The fiber counts of the centered union would be (k−x)/p+x over zero and (k−x)/p over each other residue. These are respectively (18488,8194,1576,1000,748,136) and (18724,7957,1812,763,511,372). The new test at p=73 still excludes the reflection union. The companion script checks this arithmetic and the q=2 witness along with the q=4 exhaustion.

These conclusions concern the reflected perfect-difference-set family only.
