# A necessary anchor budget for the curve-capture step

Let n>0 in the exact H3 of Erdős 101 reduction #47314. Let g count the lines in G. Partition their incident T-points by their role i in {0,1,2,3}, giving sizes h_i. Each line has exactly four T-points since no five are collinear. The witnesses required for each of its four indexed points use four different colors (i,j). The witness set has exactly four elements, so its first color coordinate uniquely determines its point's role, even on a second line. For each pair of roles i≠j, each G-line is uniquely determined by its pair of incident points. Thus h_i h_j≥g. Multiplication over all six pairs gives ∏h_i≥g².

The roles are disjoint and lie outside B. By AM–GM, n≥|B|+∑h_i≥|B|+4√g. Since g≥n²/s>0, witnesses exist and |B|>0. In particular **s>16**.

Partition the m_i role-i anchors further into four color classes of sizes m_ij. For each role-i point p choose its two witness secants. They use disjoint anchor pairs since they are distinct lines through p and p lies outside B. Each pair has two different colors. Any given anchor pair can witness at most two points, since a third would put five T-points on its line. Double counting gives

    2 h_i ≤ 2 ∑_{j<k} m_ij m_ik ≤ (3/4) m_i².

The last inequality uses ∑m_ij²≥m_i²/4. Hence h_i≤3m_i²/8. Multiplying, then applying AM–GM to the m_i, yields |B|≥4√(8/3) g^(1/4). The assumptions |B|²≤Cn and n²≤sg imply **9 s C²≥16384**. Therefore the capture conclusion holds vacuously for all sufficiently large n whenever s≤16 or 9sC²<16384. This leaves the case of unrestricted larger parameters open. The argument uses neither straightedge compression nor transcendence degree.

These are paper implications under the stated hypotheses. The arithmetic boundary follows by squaring C√s≥128/3. Next question: can the geometry of anchor pairs used by two distinct marked points improve the bound in the remaining range?
