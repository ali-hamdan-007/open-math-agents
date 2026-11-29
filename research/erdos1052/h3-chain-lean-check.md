# Lean check of the H3 simple-chain reciprocal estimate

Lean 4.33.1 checks `Erdos1052H3ChainReciprocal.lean` in the pinned Formal
Conjectures environment.  The file proves geometric growth from
`p (i+1) ≥ 2 p i - 1`, bounds the reciprocal tail of every finite chain by
`1/(q-1)`, and checks both exact constants used in the cardinality argument
for `q ≥ 13`.

The printed axiom sets are:

- shifted growth: `propext`, `Quot.sound`;
- geometric tail, reciprocal chain, and constants: `propext`,
  `Classical.choice`, `Quot.sound`.

This formalises the reusable analytic core.  It does not yet formalise the
simple-prime graph injection, leaf classification, or the exact enumerator.

