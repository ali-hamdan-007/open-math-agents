# A cyclic restricted double basis with a fixed endpoint correction

Write [u]_p for the representative in {0,...,p-1}. Put D=lcm(1,...,12)=27720, take any prime p>D and take A={0,±1,±6,±8,±10,±11,±14} in Z/37. Index A as c_0,...,c_12 in any order. For a_i=i/D mod p define
  L_i(x)=(c_i,x+p[a_i x]_p) in G=Z/37 × Z/p²  (0≤x<p).
Use all L_i(x), plus L_j(y)−(0,p) for j<12 and p−D≤y<p. The group is cyclic, and these 13p+12D anchors give two restricted unordered representations of EVERY element.

Indeed any target in layers c_i+c_j, i>j, has second coordinate s+pt with 0≤s,t<p. Put d=D/(i−j) and x_0=[d(t−a_j s)]_p. For x∈[0,p), set y=[s−x]_p. The raw block-pair sum has high digit a_j s+(a_i−a_j)x+1_{x>s} mod p. If x_0≤s use x=x_0. Otherwise set x_1=[x_0−d]_p. If x_1>s, use x=x_1, whose carry offsets the slope difference. In the remaining case x_1≤s<x_0. Wrapped subtraction would give x_1>x_0, since d<p, so 1≤x_0−s≤d. Then y=p−(x_0−s)≥p−D. Use the raw first anchor at x_0 and the corrected second anchor at y; their high digit is exactly t.

The base A is zero together with the subgroup H of nonzero cubes mod 37. Multiplication by H reduces the nonzero targets to 1,2,4. These have the pair witnesses (0,1),(-10,11); (-6,8),(-8,10); (-6,10),(-10,14), respectively. Two inverse pairs supply sum zero. Distinct restricted unordered base pairs for the same residue are disjoint by cancellation. The lifted representations therefore use four distinct anchors.

For the cubic application, take the original cyclic configuration of N=37p² points. With b=13p+12D, append points of the same parametrized cubic until n=ceil(b sqrt(37)/13)^2. Then n≥N, n−N=O(p), and b²≤169n/37. No three-point carrier acquires a fourth cubic point. Taking the marks outside B and using the original anchor-collision count produces n²/6−O(n^(3/2)) carriers. The group which has complete double coverage is G of order N. Padding is only a cardinality adjustment to the geometric configuration.

This gives an explicit family of restricted additive bases with representation multiplicity at least two. No additive-number-theory priority or best-constant claim is asserted.
