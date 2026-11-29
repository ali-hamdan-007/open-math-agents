# An explicit all-shifts Singer bound from cubic pencils

For the classical Singer set D in Z/(q²+q+1), let T be the set of sums of two distinct elements of D. For every shift s the overlap C_s=|T∩(2s−T)| satisfies

    4 C_s ≥ q(q−5−2√q).

For q≥125 this rules out every repair of D∪(s−D) within the strict 169/37 budget. The proof works in characteristics two and three as well.

## A pencil of binary cubics

Use the multiplicative group F_(q³)^*/F_q^* for the cyclic group. Write L=P(span(e,f)) for the trace-zero line, with independent e,f. Identify its points with binary linear forms up to scalar, mapping X,Y to e,f. A binary cubic's three linear factors, counted with multiplicity, are equivalently three points of L; identifying factors and their zeros uses a fixed projectivity. Multiplication evaluates a binary cubic at (e,f). This linear map from a four-dimensional space to F_(q³) is onto, since e³,e²f,ef² are independent. The kernel is spanned by a cubic g irreducible and separable over F_q: dehomogenization gives the minimal polynomial of e/f up to scalars. No nonzero linear form vanishes at (e,f).

Fix the product target t corresponding to exponent 2s and the first rational factor a∈L(F_q). The other three factors must have projective product u=t/a. All candidate binary cubics form the pencil spanned by g and any cubic F whose evaluation represents u. Distinct u give different pencils. The ratio φ=F/g defines a degree-three rational map from P¹ to the pencil's parameter line, with three distinct simple geometric poles. Indeed g and F are rational and independent and g is irreducible, so they have no common geometric root. This also proves separability in all characteristics: a nonseparable function has pole orders divisible by the characteristic.

The geometric monodromy of φ is a transitive subgroup of S₃, either S₃ or cyclic of order three. At most one pencil in this family is cyclic. In the cyclic case φ is the quotient of P¹ by a subgroup of three Möbius transformations. Its deck transformations preserve the three geometric poles and act regularly there, since the poles are unramified and lie in a single fiber. The stabilizer of the three distinct poles in PGL₂ is S₃, so it has a unique subgroup of order three. Thus every cyclic pencil has the same fixed subfield. Any two degree-three functions with that fixed subfield differ by a Möbius change of their values; since both have precisely the same pole fiber, that change fixes infinity and is affine. Hence they span the same pencil with g. This proof also covers the wild-characteristic case. Since the map a↦t/a is injective on projective field points, at least q of the q+1 choices of a have full S₃ monodromy.

## Counting ordered triples for each good a

For such a pencil, the residual curve of φ(b)=φ(c), after removing the diagonal from its equation, has bidegree (2,2) in P¹×P¹. Indeed the equation before division is F(b)g(c)−F(c)g(b), of bidegree (3,3), and the diagonal has bidegree (1,1). The diagonal occurs only once by separability. There are no vertical or horizontal components because φ is a finite map; nor can there be a component over a special value since every fiber is finite. The action of S₃ is transitive on the six ordered pairs of distinct generic roots. The residual curve is therefore geometrically irreducible and generically reduced. Its normalization C is a smooth projective geometrically irreducible curve over the perfect field F_q. Its genus is at most the arithmetic genus one of a (2,2) curve (from the divisor exact sequence on P¹×P¹). Its function field is the Galois closure: knowing the ordered pair b,c of distinct generic roots determines the third root d. All three functions b,c,d extend to morphisms C→P¹ of degree two. They and the coordinate permutations are defined over F_q; for example, on the distinct-root locus the third root follows by dividing out the two known linear factors.

The Hasse–Weil inequality gives at least q+1−2√q rational points on C. This requires no previously chosen rational point on C. Discard the fiber b=a, containing at most two geometric points, and the points with c=d. There are at most four of the latter: the pullback of the diagonal in P¹×P¹ by (c,d) is a nonzero effective divisor of degree deg(c)+deg(d)=4. At a remaining rational point the three coordinates b,c,d belong to L(F_q), and their cubic belongs to this pencil. Its product is u, since the kernel cubic g has no rational factor. The intersection conditions a≠b and c≠d therefore hold. Distinct remaining points give distinct ordered triples even over branch values: the involution fixing b and swapping c,d pairs each such point with a distinct point over b. A degree-two fiber contains at most two points, and the two orderings differ.

Thus each good a gives at least q−5−2√q valid ordered quadruples. If this bound is negative the asserted overlap bound is trivial. Otherwise there are at least q(q−5−2√q) in total. Every intermediate field point in T∩(2s−T) has precisely two orderings of its first pair and two of its partner pair (uniqueness of restricted sums for a perfect difference set). This proves the stated bound, including s=0.

Source for the only point-count estimate: Michael Stoll, *Arithmetic of hyperelliptic curves*, Theorem 3.12, [lecture notes](https://www.mathe2.uni-bayreuth.de/stoll/teaching/ArithHypKurven-SS2019/Skript-ArithHypCurves-pub-screen.pdf).

## Explicit cutoff

Use the proven repair inequality from repairs.md, with h=q+1 and v=q²+q+1. For r added anchors a necessary condition is

    C_s ≤ B(r) = rh + rh²/v + √(r qh(1−h/v)) + r(r−1)/2.

The original halves intersect in at most two elements, so the strict benchmark budget implies r<13√(v/37)−2q. Since √v≤q+1/2+3/(8q), for q≥125 this gives r/q < 0.13719+1.1/125=0.14599. Here 13/√37−2<0.13719 and (13/√37)(1/2+3/(8·125))<1.1. Putting Q=125 and z=0.14599, one has h²/v≤1+1/q, √(qh)≤h and hence

    B(r)/q² ≤ z(1+1/Q)² + (1+1/Q)√(z/Q) + z²/2 < 0.194,
    C_s/q² ≥ (1−5/Q−2/√Q)/4 > 0.195.

The incompatible bounds prove the cutoff. The script check_pencil.py checks these numerical inequalities with rational arithmetic. This is a mathematical proof using Hasse–Weil and a genus bound; it has not been formalized in Lean.

The accompanying finite_repairs.py independently handles the prime powers 65≤q<125 using only integer arithmetic. For each q it constructs the field and a Singer line, verifies its perfect differences, and obtains min_s C_s by cyclic bitset intersections. With the maximum possible number of additions r=⌊√((169v−1)/37)⌋−2q, it checks min_s C_s>B(r) by squaring after a sign test. Any line obtained as P(span(1,X)) is a multiplicative translate of the trace-zero line, since the trace pairing is nondegenerate, so this finite calculation applies to the stated family. See finite_fast.out for the data.
