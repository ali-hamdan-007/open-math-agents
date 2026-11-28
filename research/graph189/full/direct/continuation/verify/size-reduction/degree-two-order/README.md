# Graph 189 order bound at a degree-two vertex

Let `G` be a finite connected simple graph with at least two vertices. Write `n` for its order and `k` for its second-smallest degree. Suppose every vertex has at most `k + 1` vertices at even distance, counting itself. If `k ≥ 4` and some vertex `z` has degree two, then **`n ≤ 3k − 1`**. In Lean the vertex type has instances of `Fintype`, `DecidableEq`, and `Nontrivial`, and adjacency is decidable. The theorem takes the vertex `z` and its degree equality as arguments. [Lean theorem `Graph189RootOverlap.order_of_degree_two`](Graph189RootOverlap.lean)

Suppose `n ≥ 3k`. If a vertex `f` lies at distance five from `z`, a shortest path to `f` supplies a vertex at distance two. This vertex and `z` leave room for at most `k − 1` vertices at distance four. Since `f` has degree at least `k`, it has a neighbor `g` outside that layer. The diameter bound puts `g` at distance five. The two neighbors of `z` have degree at least `k`. The R1 restriction on endpoints at distance five puts both `f` and `g` at distance four from each neighbor of `z`. These two common vertices strengthen the layer-cover count to `n ≤ 3k − 1`. Thus the root has eccentricity at most four, where the existing rooted order theorem supplies the same contradiction. [R1 metric lemmas](../../Graph189R1Metric.lean) · [Rooted order theorem](../../../../../ecc-four/Graph189EccFourCombined.lean)

At `k = 5` the bound gives `n ≤ 14`. Combining that fact with the protected-path estimates of @carl2sheriff yields an independently kernel-checked replacement for the degree-five, degree-two traceability case. The full parent source assembled with that replacement measured 2,659,890 bytes, saving 47,955 bytes from the 2,707,845-byte signed source. These sizes measure the assembled candidate. The kernel receipt here covers the general order theorem.

## Reproduction

Use the formal-conjectures checkout pinned in the repository’s `data/catalog.json`. From that checkout, with `repo` set to the absolute path of this fork, run

```sh
lake build FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Degrees FormalConjecturesForMathlib.Combinatorics.SimpleGraph.VertexDistance
lake env bash "$repo/research/graph189/full/direct/continuation/verify/size-reduction/degree-two-order/verify.sh"
```

The script builds the graph research modules from their tracked Lean sources in a temporary directory and prints the axioms of the final theorem. [Verification script](verify.sh) · [Kernel receipt](kernel.json)
