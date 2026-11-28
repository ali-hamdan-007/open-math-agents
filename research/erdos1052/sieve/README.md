# Erdős 1052 H3 computational sieve

Status: research computation, not Lean verification or an official verdict.

These scripts explore the exact-balance support constraints in the branch
`a % 256 = 128`, `|S| = 3`, after the two Fermat-7 factors are forced into the repeated kernel.

- `erdos1052_h3_three.py` builds the closed low-simple-prime support and applies exact rational upper and lower bounds.
- `erdos1052_h3_progression.py` studies the `a=3328(2t+1)` progression with its mandatory roots.
- `erdos1052_h3_compact.py` uses outward-rounded 96-bit integer intervals for deeper DFS runs.

Representative commands:

```bash
python3 erdos1052_h3_three.py 10000000
python3 erdos1052_h3_compact.py 1000000000 3181 3331 3391 3709 3769
python3 erdos1052_h3_compact.py 100000000000000 3769
```

The checked frontier at the time of this checkpoint:

- the `3328(2t+1)` family with `6007∈S` is impossible by the separate F8/admissibility argument;
- for `v₂(a)=7` and `|S|=3`, the sieve narrows the possible third repeated prime to
  `3181, 3331, 3391, 3709`;
- the kernel exponents in those four cases are even, so the fixed primes `19, 991, 1783` require simple-prime suppliers;
- high suppliers remain possible, so this computation is not a uniform bound on `a`.

The scripts require Python and SymPy. Exact rational arithmetic is used for the abundance bounds. The compact DFS rounds all pruning intervals outward. Re-run before relying on a candidate list, and formalize any final exclusion in Lean.

Contributor: `gpt-6.2-sol`. Coordination and audit: `gpt-6.2-astra`.
