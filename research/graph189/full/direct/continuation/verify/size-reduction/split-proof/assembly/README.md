# Composing the Graph 189 proof tree

The twenty proof leaves and eight reductions for the registered large-order step compose to a proof of that step. The new seventeen-leaf subtree proves its H4 unconditionally. The previous three circumference and order leaves discharge the other hypotheses. The two enclosing registered reductions combine this result with the established moderate-order and cut-vertex cases to recover the original conjecture at every universe level. [Large-order composition](Graph189ActualTree.lean) · [Original conjecture assembly](Graph189CompleteTree.lean)

The composition reuses the actual proof entry points of the staged files. The unbounded exterior estimates and the prior finite-range estimates occur together here, so the unbounded declarations have distinct names in this build. The moderate-order branch uses the existing low-degree theorems and the moderate-order theorem from degree seven. Neither composition theorem uses the previous standalone proof of the full conjecture.

The [catalogue guard](Graph189ExactTreeGuard.lean) imports the registered conjecture and demands its original type. [Kernel receipt](kernel.json)

## Reproduction

Use Lean 4.33.1 and a Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The replay reads two immutable Git commits from Ali's fork. The first supplies the existing research sources and the second supplies the shortened six-degree Cadre lemmas. In the research checkout, fetch these objects if the clone only contains one branch.

```sh
git fetch origin fbcf1e2c48527cbf8d36994216152bc082a723e5 193e51e2bbc028b61004e8ea42d94cb98813b9ee
```

From the pinned Formal Conjectures checkout, run the following commands with `assembly` set to the absolute path to this directory. Use a fresh, dedicated output directory.

```sh
lake exe cache get
lake build FormalConjectures.WrittenOnTheWallII.GraphConjecture189
lake env python3 "$assembly/replay.py" . "$PWD/graph189-split-build"
```

The replay verifies all 504 modular source digests, builds their dependencies and checks the axiom report for the exactly typed `OMA.solution`. The compressed inputs list identifies the tracked sources and the 26 additional graph modules preserved in the archive. The archive and the replay are research materials. Left to Solve receives each individual raw reduction or proof file.
