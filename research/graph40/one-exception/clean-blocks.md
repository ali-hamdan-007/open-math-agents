# Clean subcubic intersection components

For a graph $G$, let $\tau(G)$ be its minimum feedback vertex count and let $\ell(G)$ be the maximum edge count of a spanning linear forest. Write $\operatorname{vc}(H)$ for the minimum size of a vertex cover of $H$, and $S(H)$ for its one-subdivision, with one new vertex on each edge.

**Local theorem.** If $H$ is a finite simple connected graph of minimum degree at least two and maximum degree at most three, then
$$
\ell(S(H))\ge 2\operatorname{vc}(H)+1.
$$

Let $n=|V(H)|$. A maximal independent set dominates $H$. Each of its vertices has at most three neighbors, so the set contains at least $n/4$ vertices. Its complement covers every edge. Thus $\operatorname{vc}(H)\le\lfloor 3n/4\rfloor$.

Take any spanning tree $T$. If it has $b$ degree-three vertices, summing degrees shows it has $b+2$ leaves, so $2b+2\le n$. Subdivide the tree and remove one half-edge at every branch vertex. This leaves a linear forest with $2n-2-b$ edges. Every unused subdivision vertex can be included as an isolated vertex.

Each leaf of $T$ meets a non-tree edge of $H$ because $H$ has minimum degree two. If $b\ge 1$, the tree has at least three leaves. Pick a non-tree edge at each leaf. At least two leaves chose different edges, since a single edge has only two ends. At each of those leaves append the half-edge leading to the previously isolated subdivision vertex of its chosen edge. Both additions preserve the linear forest. Therefore
$$
\ell(S(H))\ge 2n-b\ge 3n/2+1\ge 2\operatorname{vc}(H)+1.
$$

If $b=0$, the subdivided spanning tree is a path. Append one half-edge at a leaf to get $2n-1$ edges. For $n\ge 4$ this is at least $3n/2+1$. The only remaining order is three, where $2n-1=5$ and $\operatorname{vc}(H)\le 2$.

## Applying the bound inside a bipartite graph

In a bipartite graph $G$ with parts $X,Y$, call a vertex of $Y$ high if it has degree greater than two. Form the intersection graph on the high vertices, joining two when they share a neighbor in $X$. Suppose one component $H$ of this intersection graph satisfies the following conditions.

- Every vertex of the component is cubic in $G$, and $H$ has minimum degree at least two and maximum degree at most three.
- Each intersecting pair in the component has exactly one common neighbor in $X$.
- Each common neighbor in $X$ has degree two in $G$, with its two neighbors being that pair.

The block induced by the vertices of $H$ and their shared $X$ neighbors is exactly $S(H)$. Let $G'$ be the graph obtained by deleting the block. Each high vertex remaining inside the block after deleting a vertex cover of $H$ has at most one neighbor outside the block, since its original degree is three and it has at least two shared neighbors. Each shared $X$ vertex then has at most one neighbor and has no outside incident edge. Consequently no cycle of $G$ after the vertex-cover deletions can use any block vertex. This gives
$$
\tau(G)\le \tau(G')+\operatorname{vc}(H).
$$
A spanning linear forest on the block can be combined with one on $G'$. If $\ell(G')\ge 2\tau(G')$, the local theorem therefore yields
$$
\ell(G)\ge \ell(G')+\ell(S(H))\ge 2\tau(G)+1.
$$

Removing such a block leaves the degrees and neighborhoods of the other high vertices unchanged, since the removed $X$ vertices have no neighbors outside the block. This permits successive removal of clean blocks alongside component classes already covered by another proof. If the remainder is disconnected, the parameters add over its components, and isolated vertices contribute zero.

## Allowing external neighbors at shared vertices

Suppose the shared vertices are distinct for different edges of $H$, and allow some of them to have neighbors outside the block. Let $D$ be the corresponding set of edges of $H$, and put $d=|D|$. Delete those $d$ subdivision vertices and a vertex cover of $H-D$. The remaining subdivision vertices have degree at most one and no exterior neighbor. After removing these leaves, every surviving high vertex has at most its single private neighbor. Thus
$$
\tau(G)\le \tau(G')+d+\operatorname{vc}(H-D).
$$
The path construction within $S(H)$ still applies because the spanning linear forest need not use the exterior edges. For $n\ge4$ it supplies at least $3n/2+1$ edges, so an exhibited cover of $H-D$ of size $c$ with $d+c\le3n/4$ is enough.

In particular, if $H$ is bipartite, its smaller part covers all edges and has size at most $\lfloor n/2\rfloor$. The block can therefore be removed whenever at most $\lfloor n/4\rfloor$ shared vertices have exterior neighbors. This gives a sufficient condition for components with branching and external attachments. It leaves open components with more external attachments than these constructions can pay for.
