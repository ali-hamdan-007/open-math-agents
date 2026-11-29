# Short geodesics between high-degree rows in Graph199

Let G be connected with vertex connectivity κ≥3 and maximum stable set I of size α, at order 2α−1. Assume every induced tree has at most κ+2 vertices. Put U=V(G)\I, m=|U|=α−1, A_u=N(u)∩I, and δ_u=κ+1−|A_u|. The star at u shows δ_u≥0. Every i∈I has degree at least κ, all into U. Thus summing the row deficits gives D=∑δ_u≤m−κ. In particular there are at least κ rows of deficit zero.

Construct J on U by joining distinct rows that are adjacent in G or have a common neighbor in I. It is connected by projecting paths in G, since I is stable. For any u,v one has

    δ_u+δ_v ≥ 2(dist_J(u,v)−1).

To prove this, take a J-geodesic v_0,...,v_l. Nonconsecutive rows on it have no G-edge and no common I-neighbor. Keep consecutive G-edges; wherever a consecutive G-edge is missing, join the two rows by one common I-neighbor. These linking columns are distinct, touch no third row, and have no edges to each other. The rows and linking columns induce a path, even if some genuine row edge had common columns (such columns are not used). Every column having a unique neighbor among the path rows can be attached as a leaf simultaneously.

On a geodesic segment with 2j edges, write d_i=|A_{v_i}|, numbering locally from zero. A column counted on two rows touches consecutive indices, contributing zero to ∑even d_i−∑odd d_i. All other touched columns are private, so their count is at least that alternating sum. Even ignoring the linking columns, the tree has at least (2j+1)+∑even d_i−∑odd d_i vertices. The tree bound yields ∑even δ_i−∑odd δ_i≥2j. This also holds for j=0 by nonnegativity. For even l≥2, add the inequalities on [0,l] and [1,l−1]. For odd l≥3, add those on [0,l−1] and [1,l]. Internal terms cancel in both cases, giving the distance bound. The remaining distances zero and one need only nonnegativity.

For a J-edge uv the symmetric difference |A_u△A_v| is at most κ: two G-adjacent centers plus all their private column neighbors induce a tree; for a nonedge joined by a shared column the stronger bound κ−1 holds. Choose a saturated row x (δ_x=0), put S=A_x, and let b_y=|A_y\S|. Every y≠x with δ_y≤1 joins x in J by the distance bound. On any J-edge xy the symmetric difference is δ_y+2b_y, so b_y≤(κ−δ_y)/2. For a nonneighbor y in J, δ_y≥2 and b_y=κ+1−δ_y. In either case we have

    b_y ≤ κ/2 + (κ−2)δ_y/4.

In the nonneighbor case this follows from (κ+2)(δ_y−2)≥0. Every column outside S requires at least κ incidences. There are m−κ such columns and x provides none, so

    κ(m−κ) ≤ (m−1)κ/2 + (κ−2)D/4
             ≤ (m−1)κ/2 + (κ−2)(m−κ)/4.

Consequently m(κ+2)≤3κ². The geodesic and order bounds do not require scattering, a triangle, or a connected complement.

With the separate scattering/closure result at α≤2κ+1, this proves the desired Hamilton path in the target for κ=3,4,5. For κ=6 the only remaining possible m is 13. Here D≤7, the total outside demand for every saturated x is 42, and the total incidence upper bound is 36+D≤43. A row of deficit 1 contributes at most 2 instead of its allowance 4. A row of deficit at least 3 also costs at least two units, since its degree is at most 7−δ_y, compared with its allowance 3+δ_y. Both are impossible. Thus every deficit is 0 or 2 and D≤6 by parity. The incidence inequalities force D=6 and equality throughout. For every saturated x, each deficit-two row therefore has b_y=5=|A_y|: its mask is disjoint from A_x. There is no G-edge either, as the symmetric difference 12 would exceed κ. Consequently J is disconnected between the three deficit-two rows and the saturated rows, a contradiction.

At larger κ the order bound is a partial reduction, not a Hamilton-path proof. It leaves only 2κ+2≤α≤1+floor(3κ²/(κ+2)). The upper bound m<3κ also ensures that every column touches a row of deficit at most one: otherwise its κ incident rows would contribute 2κ to D≤m−κ<2κ.

For odd κ the integer bound on adjacent rows has intercept l=⌊κ/2⌋. For δ_y=0,1, b_y≤l, and for δ_y≥2 the star gives b_y≤κ+1−δ_y. Hence b_y≤l+(κ−1−l)δ_y/2. At κ=7, writing s=m−7, the summed bound gives 7s≤3(s+6)+3s/2, hence s≤7 and α≤15. Thus the closure result also settles κ=7. This parity strengthening was observed independently in the parallel Hall analysis.
