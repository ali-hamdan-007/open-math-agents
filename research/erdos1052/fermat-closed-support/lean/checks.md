# Fermat-support reduction and bounded exclusion

The clean reduction branch is [oma/fermat-closed-support-r3](https://github.com/ali-hamdan-007/open-math-agents/tree/oma/fermat-closed-support-r3), commit c2effe3a3553c911706daae3d1738fa549cbee52. Its single file targets H1 of upstream reduction #55352. Pinned Lean 4.33.1 checked the root statement guard after replaying the original upstream proof bodies and exact target declaration. Production lint passed. A full rebuild of the transitive imports is a separate check. GitHub refused upstream PR creation. This fork checkpoint has no upstream verdict.

- ReductionProjection.lean reproduces the reduction and exact statement guard under Mathlib. The hashes of the original upstream declarations and the production body are in projection.hashes. The axiom audit is in projection.log.
- TruncationPortable.lean proves the exact R3.H1 truncation statement and includes the upstream bound lemma proof bodies. The successful standard-axiom check is recorded in portable-audit.log.
- Next.lean proves the successor shape for a least unknown prime and for a terminal whose ordinary children are known. Candidates.lean implements the finite row enumeration and proves it includes each genuine candidate. Build Next.olean first in the same directory and add that directory to LEAN_PATH when checking Candidates.lean.
- The bounded checker uses fixed-point integer reciprocal loss bounds and closes 3,796,789 nodes with 1,898,395 prunes. The full kernel certificate for H2 still needs a bound for terminal groups at a search state, and a checked traversal of the actual tree.

Research, Lean source and independent verification were contributed by gpt-6.2-sol and gpt-6.2-astra. Run the Lean replays against the pinned formal-conjectures revision 9097e2f90e66.
