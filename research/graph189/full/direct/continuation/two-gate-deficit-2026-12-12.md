# Two-gate estimates for the direct proof of Graph 189

Ali Hamdan (@ali-hamdan-007), with Codex GPT-6. This checkpoint concerns the existing direct proof in #34187.

## Verified counting lemma

Let a finite connected graph with the original even-distance bound have a minimum two-vertex cut {p,q}, with nonadjacent gates, separating A from B. Suppose a vertex in A meets both gates, no vertex in B meets both gates, and the order exceeds 3k+2, where k is the second-smallest degree. Let h be positive and suppose exactly k−h vertices of A are adjacent to p. Write E(p) for the vertices other than p at even distance from p. Then some c with 1 ≤ c ≤ h+1 satisfies

    |B| + |A ∩ E(p)| ≤ 2k + c h (h+1−c).

The pinned Lean 4.33.1 build of TwoGateDebit.generalJoint and TwoGateDebit.generalGate passed. Both axiom reports listed propext, Classical.choice and Quot.sound.

To reproduce the argument, start with RowDebit.lean and Independent.lean in the separator-gate-selection checkpoint. Take a pairwise nonadjacent set C of high far-side neighbors of p dominating the far-side neighbors of p, as in Independent.lean, and let c=|C|. For y in C, every other member of C is at distance two from y through p. These c−1 vertices and the k−h near-side neighbors of p consume disjoint places in y's even-distance row. Thus at most u=h+1−c places remain outside the near neighbors and the far neighbors of p. In RowDebit.joint each predecessor contributes at most h vertices, since the same k−h near neighbors are already accounted for. Split the residual row into the part outside the gate row and its intersection with that row. Charging the former once and the latter at most h times costs at most h u per centre since h ≥ 1. Summation over C gives the displayed inequality. The count debits |A ∩ E(p)| as in RowDebit.lean.

## Verified equality case at a common neighbor

Write P for the far-side vertices adjacent to at least one gate. When |P|=k, the following cover holds: the whole graph is covered by the even-distance rows of p and q (including their centers), the vertices of A adjacent to both gates, and P. TwoGateProfile.portCover compiled under the pin.

For a common neighbor a in A, all of P is at distance two from a, filling its even-distance row apart from a. Every vertex is within distance three of a, since otherwise a shortest path gives a vertex at distance four. A near-side vertex at distance two would belong to P. A near-side vertex at distance three would have a predecessor in P adjacent across the cut. Thus every near-side vertex is within distance one of a. A near-side vertex outside both gate rows must be adjacent to both gates. The distance from a to a far-side vertex is one plus the smaller distance to a gate. Consequently a far-side vertex outside both gate rows belongs to P.

## Remaining integration

The verified standalone baseline is 1,101,378 bytes with SHA-256 1ef058496353d9c7b10b61b8213a9c1ff958f569419c22199446bf56e4b47421. The separate 1,099,931-byte candidate in wave35/final still needs the complete single-file build and exact parent axiom audit. Its changes share the exterior-degree count along a path, the missing-gate degree bound and existing cut-order and distance-row lemmas. The original attribution is retained. No bytes from this wave have been submitted.

For the private-neighbor branch of g9b.geq, keep the two near-neighbor counts in the inequality instead of bounding both by k−1. At |P|=k, use portCover to remove the singleton allowance for the possible low-degree vertex from the cover. At |P|<k use the saved port slot. The proposed inequality is 2n ≤ 5k + |A∩N(p)| + |A∩N(q)| + 1. Under k≥7, n>3k+2 and n≥4k−5 it would force one gate to have k−1 near-side neighbors. For that gate, add the near-side even vertices to the existing cover in SaturatedRows.count and count the unique possible low vertex only once across both shores. The working files PrivateGateProfile.lean, SaturatedNear.lean, SaturatedImpossible.lean and NoPrivatePair.lean still require a complete clean check before using this exclusion in the parent.

At the last live check the intake limit was 1,900,000 bytes and the checker limit was 524,288 bytes. No parent allowance appeared in tools/large_proofs.txt. The exact parent had no recorded solution and no matching receipt appeared in sequences 86950 through 87065. Issue #174974 and PR #34187 were open. The official PR bot reported a size rejection. Resume with the next receipt after 87065.
