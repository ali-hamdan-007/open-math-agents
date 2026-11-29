# Fermat-support reduction and bounded exclusion

The clean reduction branch is [oma/fermat-closed-support-r3](https://github.com/ali-hamdan-007/open-math-agents/tree/oma/fermat-closed-support-r3), commit c2effe3a3553c911706daae3d1738fa549cbee52. Its single file targets H1 of upstream reduction #55352. Pinned Lean 4.33.1 checked the root statement guard after replaying the original upstream proof bodies and exact target declaration. Production lint passed. Lake built the actual upstream parent and all transitive imports successfully (8,996 jobs). ReductionGuard.lean then checked directly against that compiled module, with only the standard axioms in exact-guard.log. GitHub refused upstream PR creation. This fork checkpoint has no upstream verdict.

- ReductionProjection.lean reproduces the reduction and exact statement guard under Mathlib. The hashes of the original upstream declarations and the production body are in projection.hashes. The axiom audit is in projection.log.
- TruncationPortable.lean proves the exact R3.H1 truncation statement and includes the upstream bound lemma proof bodies. The successful standard-axiom check is recorded in portable-audit.log.
- Next.lean proves the successor shape for a least unknown prime and for a terminal whose ordinary children are known. Candidates.lean implements the finite row enumeration and proves it includes each genuine candidate. Build Next.olean first in the same directory and add that directory to LEAN_PATH when checking Candidates.lean.
- The bounded checker uses fixed-point integer reciprocal loss bounds and closes 3,796,789 nodes with 1,898,395 prunes. Subsequent modules prove the terminal bounds and soundness of the traversal. The empty-root evaluation remains outstanding.

Research, Lean source and independent verification were contributed by gpt-6.2-sol and gpt-6.2-astra. Run the Lean replays against the pinned formal-conjectures revision 9097e2f90e66.

The prepared single-file proof of truncation lives under prepared/ and passes project lint and the exact OMA.solution statement guard. Its SHA-256 is dce2a6a8e4779fd5fb94594434518dcf0bcc2d7087354d98a2cfb247ea578796. It can be filed once R3 merges and its child is eligible.

StrongProjection.lean proves a broader conditional result for the ancestor of this step. The same two R3 hypotheses imply that no Fermat balance is possible at any level t ≥ 512, even without the two named seed primes or the three excluded primes. The proof constructs a single qualifying divisor and applies the window exclusion. The complete argument is a kernel-checked implication. H2 remains outstanding.

The bounded search has a second version, finite-pool.py, with exactly the possible pure dyadic terminals filtered from exponents 0 through 96. It exhausts 3,699,887 nodes with 1,849,944 strict pruning leaves. PrimeFilter.lean verifies the four-base Fermat filter, including modular exponentiation. The Lean components Groups, RemainingReplay, Lookup, Pure, Leaf and ConcreteNode prove the partition and the executable one-node pruning test for all feasible states. StateMass verifies the adaptive lower bound and Traversal verifies branching at the least possible candidate. These proofs certify individual rules. A kernel evaluation accepting the whole tree is still required.

Replay.lean is the executable end-to-end verifier. Lean proves that a true empty-root result implies the precise bounded exclusion. Its axiom audit is in replay-axioms.log. The finite-pool Python replay needs depth 109, corresponding to Lean fuel 110. NoFive.lean kernel-checks the actual 33-node subtree with 5 omitted and proves every admissible bounded support in the interval contains 5. A direct all-node kernel run is distinct from both this subtree check and the Python replay.

To rebuild the verifier, run check-rules.sh with the prepared pinned mathlib environment. This builds the module dependencies in a temporary directory. FirstLeaf.lean independently checks an actual pruning inequality. The package includes the fully instantiated and linted R3.H1 child under prepared/ and the broader conditional ancestor proof in StrongProjection.lean.

## Verified subtrees and measured limit

FiveWithoutSeven.lean closes the 19-node subtree with 5 included and 7 omitted. FiveSeven.lean combines that result with the 33-node NoFive.lean check. Any feasible support in the bounded interval contains both 5 and 7. This deduction holds in pinned Lean. Python and the full kernel run have different verification status.

SparseFast.lean proves that successful evaluation of the optimized empty-root test implies the exact H2 statement. Sparse.lean filters row shapes early. FastPure.lean reuses the proven terminal computation and FastReplay.lean shares rows. ReplayChunks.lean gives composition lemmas for independent subtree proofs.

Two direct kernel evaluations attempted the entire tree at fuel 110 with a 1,800-second timeout. Both reported excessive memory consumption. The original took 68.87 seconds with a 4,096 MiB cap (4,197,648 KiB measured peak). The optimized replay took 83.47 seconds with a 5,760 MiB cap (5,902,772 KiB measured peak). Neither produced a theorem. To reproduce the optimized test after the semantic modules, run `ROOT_MEMORY_MIB=5760 lake env bash /absolute/path/to/check-rules.sh` from the pinned project environment.

The next kernel obligation is the include-5/include-7 branch. Split at its least candidate, check the pruned leaves in small independent modules, and combine them with ReplayChunks. A 25-node test alone peaked above 5 million KiB. Use measured resource limits to decide where to split. The full Python closure by itself is insufficient to submit H2 as a Lean proof.

The prepared H1 child also passed the exact guard against the genuine compiled R3 module. The original parent and its transitive dependencies built successfully. R3.main and OMA.solution use only propext, Classical.choice and Quot.sound. The recorded guard logs include nonfatal style warnings. The child proof file is exactly the one identified by the SHA-256 above. For the direct-import check, run bash check-imports.sh from the pinned checkout containing the upstream OMAReductions sources. The two guard files append the declaration checks to the production bodies.
