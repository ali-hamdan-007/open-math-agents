# Lean replay for the two explicit excluded products

RankTwo.lean proves the following for a unitary perfect number with exactly two repeated odd primes, including 5, and with no odd factor of valuation one congruent to 2 modulo 3. Here $u$ is odd.

| Factorization exponent of 5 | Excluded divisor of $u$ | Lean theorem |
| --- | ---: | --- |
| $2u$ | 568861 | RepeatedComponent.excludes_568861 |
| $4u$ | 328609 | RepeatedComponent.excludes_328609 |

The proof lifts two exact unitary-factor divisibilities from smaller odd layers and applies RepeatedComponent.unique_inert from Generic.lean. The axioms are reported by the final commands in RankTwo.lean.

Use Lean 4.33.1 and Lake on PATH, the formal-conjectures checkout at 9097e2f90e66d2f6244209cb1c07f7120d17ec53 with the Mathlib cache installed, and an open-math-agents checkout containing the four ancestor reductions, such as the author fork tree at 44777e946122b39c3918cafb7ca17e07e31057e4. Run:

    bash replay.sh /path/to/formal-conjectures /path/to/open-math-agents

The script compiles RankTwo.lean and its shared dependency ../../Generic.lean. It stages the open-math-agents dependencies in a fresh temporary directory and reuses compiled ancestor modules only if their source matches. Set REBUILD=1 to compile the ancestors from scratch.

The source SHA-256 of RankTwo.lean is 1d4264e69f6ccaad4bb16206c8b26172208d1305db4a065b00e682b931b25a0d. The argument for infinitely many products and the published Wieferich cutoff are discussed in the parent README.
