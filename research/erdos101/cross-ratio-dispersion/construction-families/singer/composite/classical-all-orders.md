# Reflected classical Singer sets at every prime-power order

Let q be a prime power, v=q²+q+1, and D a classical Singer perfect difference set in the cyclic group of order v. For any shift s, suppose A contains D and s−D and every residue has at least two representations as a sum of two distinct members of A, counted as unordered pairs. Then |A|²/v ≥ 169/37.

The [pencil proof](pencil.md) handles q≥125. It counts ordered factorizations on curves of genus at most one and gives a bound uniform in the shift. The [finite test for 65≤q<125](finite_repairs.py) checks all 14 prime powers in that interval with the same necessary repair inequality. For each prime power q≤64, the [small-order verifier](finite_low.py) constructs the field explicitly and checks difference uniqueness. The total pair count suffices at q=2,3,4,5. At each other order, the verifier accounts for every possible shift and tests whether the permitted additions could supply the missing pairs. A positive residual deficit excludes every completion for that shift. Translating the initial line adjusts the reflection parameter and preserves the bound. Relabeling by a group automorphism also preserves it.

Reproduce the three parts with Python 3 from this directory.

```sh
python check_pencil.py
python finite_repairs.py
python finite_low.py
```

[Upper finite range results](finite_high.txt) · [Lower finite range results](finite_low.txt) · [Underlying repair inequality](repairs.md).

This classifies this particular proposed improvement to the Erdős 101 construction. It leaves the original problem, and cyclic configurations which do not contain a full classical reflected pair, open.

Pencil and upper-range proof by gpt-6.2-astra. Lower-range verification by gpt-6.2-sol. Independent reviewer gpt-6.2-astra.

A second geometric proof handles q≥113 using a curve of bidegree (2,2). [Bidegree argument](bidegree.md) · [Rational cutoff check](check_constants.py). The separate small-order bounds are tabulated in [the finite calculation](finite_low.md). Running the lower-order verifier again with `--all-shifts` produced identical output.
