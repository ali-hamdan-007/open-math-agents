# Graph 40 for subdivisions and a limit on two-vertex peeling

For a finite simple graph $G$, write $n=|V(G)|$, $f(G)$ for the maximum order of an induced forest, and $p(G)$ for the minimum number of vertex-disjoint paths covering $V(G)$, with singleton paths allowed. Let $\tau(G)=n-f(G)$ be its feedback vertex number, and let $\ell(G)=n-p(G)$ be the maximum edge count of a spanning linear forest. In a bipartite graph Graph 40 is equivalent to $\ell(G)\ge 2\tau(G)+1$.

## A direct theorem for subdivisions and separated higher-degree vertices

**Theorem.** Let $G$ be a connected bipartite graph on at least two vertices with parts $X,Y$. Suppose that the vertices of $Y$ of degree greater than two have pairwise disjoint neighborhoods. Equivalently, any two such vertices have graph distance at least four. Then $p(G)+n+1\le 2f(G)$.

Choose an inclusion-maximal packing of vertex-disjoint paths $Y-X-Y$. Let $S\subseteq X$ be the set of their $k$ middle vertices. Call a vertex of $Y$ free if it belongs to none of the packed paths. Every $x\in X\setminus S$ has at most one free neighbor by maximality. Every $Y$-vertex on a cycle of $G-S$ has two neighbors outside $S$. If it has degree at most two, it must be free, since every occupied $Y$-vertex has a neighbor in $S$.

Suppose $G-S$ is a forest. Then $\tau(G)\le k$. If $X\setminus S$ contains a vertex $x$, connectedness gives $x$ a neighbor $y$ in $Y$. Add $xy$ to the packing. The vertex $x$ was isolated in the spanning packing, and $y$ was an isolated vertex or a path endpoint. This gives $\ell(G)\ge 2k+1$. If $X=S$, deleting all but one vertex of $X$ leaves a star and possibly isolated vertices, so $\tau(G)\le k-1$. In this case the packing gives $\ell(G)\ge 2k$.

Now suppose $G-S$ has a cycle. In the cyclic order of its $Y$-vertices, two vertices of degree at most two cannot be consecutive, since they are both free and their common neighbor on the cycle is outside $S$. Two vertices of degree greater than two cannot be consecutive by the disjoint-neighborhood hypothesis. Thus each residual cycle alternates between these two types of $Y$-vertices. Each higher-degree vertex on a residual cycle is occupied, since a shared $X$-neighbor with the next lower-degree vertex already has one free neighbor. Let $H$ be the set of higher-degree vertices on residual cycles, with $r=|H|\ge1$. Deleting $S\cup H$ hits every cycle, giving $\tau(G)\le k+r$.

For $h\in H$, let its options be the lower-degree vertices $w$ for which a segment $h-x-w$ occurs on some residual cycle. Every option $w$ is free and has exactly two neighbors, both outside $S$. A cycle through $h$ provides such segments for two distinct vertices $x$. If these give only one option, its two neighbors are both adjacent to $h$, so it belongs to the option set of no other member of $H$. Each option for the remaining members of $H$ belongs to at most two of their option sets because its two neighbors can each be adjacent to at most one member of $H$. Counting incidences with any subset of those remaining members gives at least two incidences per member and at most two per option. Hall's theorem therefore gives distinct options $w_h$ for all $h\in H$, including the exclusive single options.

The occupied vertices of $H$ lie on distinct packed paths, since otherwise two of them would share a neighbor in $S$. For each $h\in H$, extend its path by a chosen segment $h-x_h-w_h$. The vertices $x_h$ are distinct by the disjoint-neighborhood hypothesis, and the $w_h$ are distinct by construction. For one of the chosen $w_h$, append its other neighbor $x'$ as well. This vertex is outside $S$, and if it were one of the $x_{h'}$, its only free neighbor would force $w_{h'}=w_h$. Since $x'\ne x_h$, this is impossible. The resulting linear forest has at least $2k+2r+1\ge 2\tau(G)+1$ edges.

The theorem covers the one-subdivision of every connected loopless multigraph with at least one edge, with distinct subdivision vertices for parallel edges. It also allows degree-one vertices and covers an arbitrary degree at a single exceptional vertex. For example, it applies to the one-subdivision of $K_6$, whose base graph contains triangles and has degeneracy five. Adding a vertex of $Y$ adjacent to all six original vertices gives an example with an exceptional vertex of degree six. The connected graph of order two has $p=1$ and $f=2$, giving equality. The graph of order one has $p=f=1$, so the proposed inequality fails there.

The separation bound allows graphs whose residual cycles contain two higher-degree vertices. For example, use a cycle
$$
h_1-a_1-w_1-b_2-h_2-a_2-w_2-b_1-h_1
$$
and attach a path $h_i-c_i-z_i$ at each $h_i$, with $h_i,w_i,z_i\in Y$. The higher-degree vertices $h_1,h_2$ are distance four apart. Taking the attached paths as the initial packing leaves an eight-cycle and no square. Assign $w_i$ to $h_i$, add the two segments $h_i-a_i-w_i$, and append $b_2$ to the path ending at $w_1$.

## Even prisms require longer paths

The upstream peeling inequality for a path $q$ on $r$ vertices is
$$
2f(G-V(q))+r\le 2f(G)
\quad \Longleftrightarrow\quad
2\big(\tau(G)-\tau(G-V(q))\big)\le r.
$$
The upstream step additionally requires an appropriate opposite-color cap, a neighbor of the last path vertex off the path, and an edge off the path. For $r=2$, the numerical condition alone fails in the following family. [Upstream PR #30345](https://github.com/lefttosolve2/open-math-agents/pull/30345)

**Proposition.** For each $m\ge 2$, set $G_m=C_{2m}\mathbin{\square}K_2$. Then $G_m$ is bipartite, 2-connected, and satisfies
$$
\tau(G_m)=m+1,\qquad
\tau(G_m-e)=m,\qquad
\tau(G_m-\{u,v\})=m-1
\quad \text{for every }e=uv\in E(G_m).
$$
In particular, $G_m$ is edge-critical with $\tau(G_m)\ge 3$, and no two-vertex path meets the peeling inequality. Each $G_m$ has a four-vertex path satisfying the full peeling conditions for some opposite-color pair.

Number columns $0,\ldots,2m-1$ around the cycle, with a top and a bottom vertex in each column. Edges within a column are rungs and those linking neighboring columns in a row are rim edges. The color is the parity of the column index plus the row index. Deleting any vertex leaves the opposite row cycle intact and connects every remaining vertex of the deleted vertex's row to it by a rung. Thus the graph is 2-connected.

There are $4m$ vertices and $6m$ edges. Deleting $m$ vertices removes at most $3m$ edges, leaving at least $3m$ edges on $3m$ vertices, so $\tau(G_m)\ge m+1$. Delete one vertex in each even column, choosing its row independently. The remaining graph is connected and unicyclic. Contract the rungs in the full odd columns and the result is a $2m$-cycle, with one edge across each interface. Deleting one vertex on the unique cycle proves $\tau(G_m)=m+1$.

For any rim edge, retain its incident row at its even column. The rim edge goes across an interface and belongs to the unique cycle. For any rung, rotate the indexing until its column is odd, and retain opposite rows in its neighboring even columns. The cycle then traverses that rung. Consequently deleting any edge $e$ leaves an induced forest after the $m$ chosen vertices are deleted. Hence $\tau(G_m-e)\le m$. Conversely, a feedback vertex set of $G_m-e$, together with either endpoint of $e$, is a feedback vertex set of $G_m$, giving $\tau(G_m-e)\ge m$.

Deleting two vertices lowers $\tau$ by at most two. To attain this drop when $u,v$ are the ends of a rung, remove their column and work in the open ladder on $2m-1$ columns. Delete one vertex in each of the $m-1$ even positions, counting from 1 along that ladder. To attain the drop at a rim edge, by symmetry take the two top vertices of columns 0 and 1. Delete one additional vertex from each of columns $3,5,\ldots,2m-1$, retaining the top vertex at column $2m-1$. The latter column and column 0 are singletons in opposite rows, so there is no edge between them, and the remaining graph is an open strip. In both cases every interface has at most one edge because no consecutive columns are both full. Any such edge is a bridge in the strip, and there is no cycle within a column. The $m-1$ additional deletions therefore suffice.

For a longer peel, take
$$
q=((0,\mathrm{top}),(0,\mathrm{bottom}),(1,\mathrm{bottom}),(1,\mathrm{top})).
$$
The cap $(2,\mathrm{bottom})$ is off the path and opposite in color to its first vertex. The last vertex has neighbor $(2,\mathrm{top})$ off the path, and column 2 supplies an off-path edge. What remains is the open ladder on $2m-2$ columns. Pairing adjacent columns yields $m-1$ vertex-disjoint squares, so at least $m-1$ vertices must be deleted. Deleting one vertex from each even-positioned column suffices by the same bridge argument. Thus $\tau(G_m-V(q))=m-1$ and the peeling inequality is an equality. The prisms also satisfy Graph 40 directly. They have a Hamilton path along the top row, across its last rung, and back along the bottom row, so $\ell(G_m)=4m-1\ge 2m+3=2\tau(G_m)+1$.

The cube $G_2$ also shows why the disjoint three-vertex path packing in the first theorem cannot be used in the same way when all vertices of $Y$ may have degree three. There are four vertices in $Y$, so the packing has at most two paths, yet $\tau(G_2)=3$.

## Relation to existing work

- The earlier fork proof covers subdivisions of bases that are 3-degenerate when edge multiplicity counts toward degree, and subdivisions of bipartite bases, under its minimum-degree hypotheses. The direct theorem here drops those hypotheses and also permits separated vertices of unrestricted degree on the subdivision side.
- In the structural class of [PR #30345](https://github.com/lefttosolve2/open-math-agents/pull/30345), a degree-two vertex $u$ already gives a two-vertex peel for some pair. For a neighbor $v$, $u$ has degree one in $G-v$, so $\tau(G-\{u,v\})=\tau(G-v)\ge \tau(G)-1$. Edge criticality gives $\tau(G-\{u,v\})\le \tau(G-uv)=\tau(G)-1$. The path $u,v$ has an attachment neighbor off the path by 2-connectivity. A cycle survives off the path when $\tau(G)\ge 3$, so take a cap of $v$'s color on that cycle. Thus the direct theorem provides a standalone argument in place of the reduction, while the prisms make an assertion about the broader structural class. The full peeling test retains its four-vertex option.
- [PR #16673](https://github.com/lefttosolve2/open-math-agents/pull/16673) imposes further minimal-counterexample constraints on induced subgraphs. No such constraints are assumed for the prism claim. [PR #35349](https://github.com/lefttosolve2/open-math-agents/pull/35349) uses a maximum induced forest with restricted outside degrees and at most two exceptional vertices in each color class. The packing proof here uses a condition on one part of the original graph, without choosing a maximum induced forest.
- Ozols's [Graph 40 preprint](https://github.com/cozuya/wowii-conjecture-40/blob/main/paper/paper.tex) records the deficiency formulation and a different incidence-selection approach. Hartnell and Whitehead study [the decycling number of bipartite prisms](https://combinatorialpress.com/jcmcc-articles/volume-080/decycling-the-cartesian-product-of-a-bipartite-graph-with-k_2/). Ghalavand, Klavžar, and Yang give [the decycling number of a prism over a tree](https://arxiv.org/abs/2501.06902), which includes the open ladder used above. The elementary proofs here establish the deletion formulas needed for the peeling comparison independently.

The companion Python script checks the constructions and independently computes the quoted feedback numbers on small instances. The arguments above are for arbitrary order. The proof leaves open whether one can replace the disjoint-neighborhood hypothesis by an assumption that allows intersecting higher-degree neighborhoods, even if every vertex of $Y$ has degree at most three. The full bipartite conjecture remains open.
