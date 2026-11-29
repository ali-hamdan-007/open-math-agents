# Verification status

- Capacity.md contains the mathematical proofs and limitations. It leaves the exact H3 uniformity claim open.
- SeedCofactor.lean compiled successfully under Lean 4.33.1, including the axiom audit. Both main theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`. Its direct bound is the cofactor plus 2 and its source path bound is twice the quotient plus 1.
- VerifiedSeedCofactor.lean reproduces the earlier Lean 4.33.1 check of the source-cofactor estimate and direct-seed case. This file has the weaker constants, 4 times the quotient plus 3 and 2 times the cofactor plus 3.
- DyadicCapacity.lean and ResidualCapacity.lean are unverified drafts. The note supplies the sharper inequalities and the residual-cancellation argument mathematically.
- Reduction.lean and ancestor0.lean through ancestor3.lean are exact merged reference sources at commit 39722811a462f8c109b4d155799cdbcadab1b443. The draft build was interrupted before any output. Empty lean-check.log and lean-direct.log do not record a successful check.

To replay the sharper checked file with the workspace's pinned checkout and runtime:

```bash
cd /workspace/scratch/bae7486c2422/fc1052
PATH="/workspace/scratch/bae7486c2422/lean1052-runtime/bin:$PATH" \
  lake env lean ../e1052_mersenne_children/SeedCofactor.lean
```
