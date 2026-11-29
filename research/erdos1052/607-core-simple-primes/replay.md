# Replay the 607-core packing proof

Use Lean 4.33.1 and the pinned formal-conjectures revision 9097e2f90e66 with the project's OMAReductions modules installed. From that project checkout run:

```sh
lake build OMAReductions.R_Erdos1052_erdos_1052_R1
lake env lean /absolute/path/to/Extended.lean
```

Extended.lean is self-contained apart from its upstream import. It includes the exact hypotheses it uses from the H3 target and prints the axiom audit. Packing.lean records the earlier four-prime comparison and the independently reproduced 105 exclusion. The later file adds the level-8 certificate. Both passed locally. Neither file proves the original H3 uniform bound.
