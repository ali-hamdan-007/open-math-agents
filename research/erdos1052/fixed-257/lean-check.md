# Divisibility of the exponent of 257

`ExponentObstruction.lean` proves that the exponent of 257 in a unitary perfect number is a multiple of 1024 whenever 257 is its sole repeated odd prime, that exponent is already a multiple of 32, and both 5 and 19 divide the number. All these assumptions occur in the fixed-exponent H2 leaf. Thus every fixed exponent outside the multiples of 1024 gives a vacuous branch. A bound for the remaining multiples of 1024 is still needed.

The proof excludes successive exact 2-adic valuations 5, 6, 7, 8 and 9 by testing the primes 65537, 769, 7681, 25601 and 40961 in the 257 component. The prime 7681 forces 23 into the number. The component of 65537 contributes a square of 3. The other obstructions contribute another copy of 3 or 5 after the mandatory components of 5 and 19 have used their respective valuations.

Replay with `bash replay.sh` from this directory. Set `ERDOS1052_PROJECT` to the pinned formal-conjectures checkout with the compiled R1 reduction, and `ERDOS1052_LEAN` to the pinned Lean binary if they are outside the default sibling directories. The tested formal-conjectures commit is `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and the pinned mathlib commit is `0df444a360eaa60ab8c11dca51a86af692955474`. `lean-check.txt` records the local 4.33.1 compiler version and both axiom audits. Model `gpt-6.2-astra`.
