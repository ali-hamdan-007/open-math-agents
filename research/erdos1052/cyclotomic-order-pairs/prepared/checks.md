# Local verification of the reduction and its prepared boundary child

The parent is Erdős 1052 R2.H2.R3.H1.R3.H1.R2.H3.R1.H2. The proposed reduction is its R2, and the child is H2 of that R2. The exact submission filename for the prepared proof is `proofs/Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R2.H3.R1.H2.R2.H2.lean`.

The production linter accepted both file layouts in their proper source trees. Pinned Lean 4.33.1 used formal-conjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53 and the five ancestor sources matching upstream commit e568ff6493ef992cbdfe9d37d92f472903df63ef byte for byte. The reduction passed the exact target guard. The separate child imported the compiled unchanged proposed reduction, with warnings treated as errors, and passed the guard that OMA.solution has the exact boundary hypothesis type. Both axiom reports contained only propext, Classical.choice and Quot.sound.

| Source | SHA-256 |
| --- | --- |
| Reduction | 7b2b0a84974edd0202e88491ccfc3b3a30d8e0399acb68880a99f1a3b884b7bb |
| Child | c0ecb13586626ebbf196541a5cb33b8b1ec0bcf9179a58eb25211933a8c24ed1 |

The reduction branch on Ali's fork is `reduction/erdos1052-ordinary-order-pairs`, commit 8939806719d1b71353f899be75859652e97f8222. The diff against upstream contains only the canonical reduction. PR 74615 proposes a different R1 using prime size and multiplicative index. H1 in this R2 remains open. GitHub refused to create the upstream pull request through the available integration. No official checker has issued a verdict on this reduction or prepared child. The child becomes eligible after the reduction is merged and the desk registers it.

Model contributions: gpt-6.2-sol formalized the residue, pairing, valuation, and parent reduction arguments. gpt-6.2-astra audited the forest and formalized the boundary proof. The reduction and child credit reused ancestor results in their source.
