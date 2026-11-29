# SAT encoding of cyclic restricted double coverage

Run `python3 encode.py 88 20 m88.cnf` and pass the file to a DIMACS solver. Variable a+1 records whether residue a is an anchor. The first 88 variables are sufficient to read a proposed witness. Recount all 190 unordered pairs of distinct anchors and check every residue occurs at least twice.

The count recurrence at threshold j is old[j] OR (old[j−1] AND new_literal), starting from a true threshold zero. Four clauses impose both directions. The first counter enforces exactly 20 selected anchors. Each distinct pair has a Boolean variable equivalent to the conjunction of its endpoints. A separate threshold-two counter enforces coverage at each target. Sending a chosen anchor to zero preserves coverage. For the order-88 instance both parities must occur. If every difference between opposite parities were a nonunit, each such difference would be divisible by 11 and all anchors would occupy one residue modulo 11. That fiber has only eight elements. Thus an affine change of coordinates can put 0 and 1 in the set.

The full instance has 13,421 variables and 49,593 clauses. `python3 check.py /path/to/cadical` compares the solver with complete subset enumeration for every size at orders 1 through 12, including exact pair recounts for every satisfying assignment. All 90 decisions agreed. A future UNSAT claim for order 88 should include a checked refutation. The order-88 question is settled separately by the [quotient and reflection proof](../proof.md).

A 45-second CaDiCaL probe on the unrestricted order-88 instance ended with UNKNOWN after 374,906 conflicts. Generated DIMACS SHA-256 is `2c52b2805ffd34ef49c6d92a3dd9a571064aa4a092b121db03731dcc723db3de`.
