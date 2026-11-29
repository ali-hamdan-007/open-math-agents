# Explicit lower bound for the overlap of restricted Singer sums

Let q be any prime power, let v=q²+q+1, and identify the cyclic group G of order v with F_(q³)^*/F_q^*. Write L for the projective trace-zero line, so its F_q-points give the classical Singer set D. Put T={a+b with a,b in D and a≠b} in additive notation. For each s∈G, put C_s=|T∩(2s−T)|.

Then, uniformly in q and s,

    4 C_s ≥ q(q+1−2√q)−4(q+1).

In particular no reflection D∪(s−D) can be completed to a restricted double basis with K²/v<169/37 when q≥113.

## Counting along the trace-zero line

Use multiplicative notation for G and write t for the class corresponding to 2s. The three geometric field embeddings give split coordinates [X:Y:Z], in which multiplication on the torus XYZ≠0 is coordinatewise and L is X+Y+Z=0. Every F_q-rational point of the projective field plane is a nonzero field element up to F_q-scalars, hence lies in the torus.

Fix a∈L(F_q) and put w=t/a=[α:β:γ]. For b=[u:v:−u−v] and c=[x:y:−x−y] on L, the condition that d=w/(bc) lies in L is the equation

    F=α v y (u+v)(x+y) + β u x (u+v)(x+y) + γ u v x y=0.

Its closure E_w in L×L is defined over F_q. Indeed on the torus the condition comes from the F_q-defined multiplication, inversion, and trace line. Clearing denominators multiplies by the product of the embedding coordinates of b and c, which is defined over F_q. The expression for F is its form in split coordinates. The curve has bidegree (2,2), and every rational point of E_w gives a quadruple (a,b,c,d), since b and c automatically lie in the torus.

Over the algebraic closure, E_w has no vertical component. The x² and y² coefficients are βu(u+v) and αv(u+v). Their only common projective zero is u+v=0, where the xy coefficient equals γuv≠0. By symmetry it has no horizontal component. If the defining polynomial factors, the only possible bidegrees of the factors are (1,1) and (1,1). Each such irreducible factor is the graph of a projective linear automorphism. At each of u=0, v=0, and u+v=0, the fiber consists of exactly the other two members of the corresponding triple on the second copy of L. Thus each automorphism permutes this triple with no fixed point. The graphs must be distinct because each of the three fibers has two distinct points. The two automorphisms are the two 3-cycles of the triple, since a projective linear automorphism is determined by the images of three points.

One of these graphs is [x:y]=[−(u+v):u]. On this graph the polynomial reduces to

    uv(u+v)[(β−γ)u+(β−α)v].

It can vanish identically only when α=β=γ. Consequently E_w is geometrically integral unless w is the identity, and there is at most one exceptional a, namely a=t if t lies on L.

## Rational points and the diagonal pairs

A geometrically integral curve of bidegree (2,2) has arithmetic genus one by adjunction on P¹×P¹. If its normalization has genus one, the curve is smooth and has at least q+1−2√q rational points by the Hasse–Weil bound. If its normalization has genus zero, it has q+1 rational points. In that case the sum of the singularities' geometric delta invariants is one, so over the algebraic closure at most one singular point has more than one branch, and it has at most two. The normalization map therefore loses at most one rational point when counting its image, giving at least q rational points on the original curve. In either case E_w has at least q+1−2√q rational points.

There are at least q choices of a for which the curve is integral. Thus there are at least q(q+1−2√q) quadruples (a,b,c,d)∈L(F_q)^4 with abcd=t. For a=b, the remaining product cd is prescribed by a and t and has at most two ordered factorizations in D, so at most 2(q+1) quadruples have a=b. The same bound holds for c=d. The factorization bound follows from the uniqueness of ordered nonzero differences in D, which makes all unordered sums unique even when equal summands are allowed. The number of quadruples with both a≠b and c≠d is exactly 4C_s, because each unordered factorization with distinct factors has two orders. Subtracting the diagonal losses proves the lower bound.

## Repair budget from order 113 onward

Write h=q+1 and let r be the number of added anchors. The reflection overlap has size at most two by uniqueness of unordered sums, so the initial union has size at least 2q. A strict benchmark improvement therefore requires r< (13/√37)√v−2q. Since 13/√37<2.1372 and √v≤q+1/2+3/(8q), for q≥113 this gives r/q<0.14672.

The finite repair inequality in repairs.md gives

    C_s ≤ B(r) = rh + rh²/v + √(r q h(1−h/v)) + r(r−1)/2.

Here h²/v≤1+1/q and qh=v−1, so √(r q h(1−h/v))≤q√r. For q≥113, it follows that

    B(r)/q² ≤ 0.14672(1+1/q)² + √(0.14672/q) + (0.14672)²/2
             < 0.16010+0.03604 = 0.19614.

The geometric lower bound instead gives

    C_s/q² ≥ 1/4−1/(2√q)−3/(4q)−1/q² > 0.19624,

where the last comparison uses √q≥√113>10.63. All decimal comparisons reduce to rational inequalities, checked in check_constants.py.

Together with the finite shift and budget checks below 113, this proves the benchmark exclusion for every classical Singer order, including every affine copy of the trace-zero set. The argument does not exclude constructions outside that family.
