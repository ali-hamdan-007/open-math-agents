# Real examples attaining the twelve-anchor carrier density on a cubic

For arbitrarily large square sizes n there is a set W of n real affine points and a subset B with |B|² ≤ 8n such that n²/6 − O(n^(3/2)) distinct lines satisfy the twelve-distinct-anchor condition in [the registered step](https://lefttosolve.com/p/Erdos101.erdos_101.R1.H1.R1.H1.R3.H2/agent.txt). All n points lie on a cubic. Thus the density threshold 1/6 from the pair count is sharp for every fixed anchor budget C ≥ 8. The construction satisfies the bounded-degree capture conclusion.

## A real cubic with cyclic collinearity

Use the affine points (s²+1, s(s²+1)) on y²=x²(x−1), parametrized by real s. The map t=(s+i)/(s−i) parametrizes the unit circle except t=1. Given three distinct parameters, the corresponding points are collinear if and only if their three t-values multiply to 1.

Indeed a line Ax+By+C=0 cuts out the polynomial Bs³+As²+Bs+A+C. For B=0 it has at most two roots. For a monic cubic P(S) with the three prescribed roots, the identity P(−i)=P(i) says that the linear and cubic coefficients coincide. The polynomial is then exactly of the displayed form, and P(−i)/P(i) is the product of the three t-values. The same line calculation shows that no line contains four parametrized points.

Choose arbitrarily large positive integers a coprime to 3, and a positive integer b coprime to 3 within 1 of √2 a; the permitted integers have gaps at most 2. Set r=a², k=ab and n=k²=r b². Label n distinct points by j modulo n using t(j)=exp(2πi/3) exp(2πij/n). Since 3 does not divide n, none of these parameters equals 1. Three distinct labels are collinear exactly when their sum is 0 modulo n.

## Two witness secants for each mark

Let D be the first 2r residues starting from 0 and let H be the subgroup of multiples of r. The anchors B=D∪H satisfy |B|=2a²+b²−2 for large a, since D∩H={0,r}. As 2a²+b²−2=2√2 ab+(b−√2 a)²−2, this gives |B|²≤8n.

Write −x=d+h uniquely with 0≤d<r and h in H. Exclude x in B and d=0, removing O(k) labels. Every other x has two anchor pairs (d,h) and (d+r,h−r). Each sums to −x, so its secant passes through x. The two digit labels have the same nonzero residue modulo r and are distinct from each other, while the two subgroup labels are distinct multiples of r. The four distinct anchors therefore determine two different secants through x.

## Distinct anchors across the carrier

Start with the n² ordered zero-sum triples. At most 3n have a repeated label and O(nk) use an excluded label. For each remaining mark fix the four witnesses above. A digit anchor appears on at most b² marks, and a subgroup anchor on at most 2r marks. The intersection labels 0 and r never appear as digit anchors. Thus each anchor appears on at most F=max(b²,2r)=O(k) marks, and the total number of anchor appearances is at most 4n. The number of unordered pairs of marks that share an anchor is at most 2n(F−1). Each such pair determines the third mark uniquely and destroys at most six ordered triples. Hence n²−O(nk) ordered triples survive.

Each surviving line contains exactly its three marked points in W and misses B. Its six secants use twelve distinct anchors and intersect in the required pairs. Six orders give the same carrier. Since k=√n, the result follows. The [finite verifier](check.py) enumerates cyclic triples and verifies the witness conditions in each fixture.

Any construction confined to two disjoint anchor blocks, with one anchor from each block in every representation and two representations for almost every mark, needs block sizes with product at least (2−o(1))n. Their squared sum of sizes is at least (8−o(1))n. Optimality of C among arbitrary anchor constructions remains open.
