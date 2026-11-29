# Candidate reduction of the fixed 257-exponent leaf

The file in `reductions/` splits the H2 step of merged reduction #60422 into three obligations. H1 asks whether 607 and exactly one of 3967 and 4111 divide every candidate. The separate arithmetic certificate supports H1. H2 and H3 ask for a bound on the binary exponent for each fixed multiple of 1024 on the respective prime supports. The reduction itself proves that all candidates have repeated exponent divisible by 1024. The two remaining uniform bounds and a Lean derivation of H1 are open.

The published parent source has SHA-256 `6e10892e443e64b45fd6b2f4ea37304195091b16dfe9018a1500fd2c7883b4f3`. Its H2 declaration agrees with the desk statement up to whitespace. Production lint passed. Pinned Lean 4.33.1 checked the reduction against that verbatim parent declaration, the project's statement guard, and the project's axiom walker. The audit returned only `propext`, `Classical.choice`, and `Quot.sound`. The exponentiation threshold warning reports a skipped evaluator shortcut. The compiler exited successfully.

The full-import attempt required seven uncached ancestor modules. Its first 9,000-line ancestor was still compiling after the project's 20-minute dependency-build budget, and the run was stopped there. The canonical file has therefore been tested against the parent declaration, with the full dependency-chain replay outstanding. No official checker verdict has been obtained.

Run `python replay_reduction.py` for the declaration-level replay. After the complete accepted parent library has been built, run `python replay_reduction.py --exact-import` for the unchanged source import. Use `--help` for explicit paths. The recorded output is in `reduction-check.txt`. Contributors used model `gpt-6.2-astra`.
