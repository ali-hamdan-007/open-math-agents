# Exterior attachments in cubic overlap blocks

Let $G$ be bipartite with parts $X,Y$, and let $H$ be a component of the
intersection graph on the vertices of $Y$ of degree greater than two. Assume
that the high vertices of this component are cubic in $G$, that $H$ is simple
and cubic, and that each edge of $H$ has a unique shared neighbor in $X$, with
different edges having different shared neighbors. The block made up of these
high vertices and their shared neighbors induces the one-subdivision $S(H)$.
By cubicity, all edges from the block to its complement are incident in the
block with a subdivision vertex. Their exterior endpoints are low vertices of
$Y$.

## Saturating the original vertices

If $J$ is a simple graph with all degrees in $\{2,3\}$, and no component of
$J$ is a cycle, $S(J)$ has a spanning linear forest with $2|V(J)|$ edges.
Start by taking two incident half-edges at each original vertex. The result
has maximum degree two. Any cycle in it contains an original vertex of
degree three in $J$: otherwise all its original vertices have degree two in
$J$, so that cycle already forms a component of $J$. At a cubic original on a
selected cycle, exchange one of its selected half-edges for its unselected
one. The subdivision vertex at the far end of the new half-edge has degree
at most one, because its incidence with this original vertex was unselected.
It is outside every selected cycle. The exchange breaks one cycle and
cannot create another. Repeat until all components are paths or singletons.

When $J$ is cubic, the construction can also ensure that any specified
subdivision vertex $x$ has forest degree at most one. Initially omit its
half-edge at one original endpoint $u$. Whenever a cycle is present, perform
the exchange at an original vertex different from $u$. Simplicity ensures
that a cycle contains at least three originals, and every one is cubic
in $J$.

## Block reduction

Call an edge of $H$ heavy if its subdivision vertex has at least two exterior
neighbors. Let $D$ be the heavy edge set. Suppose $D$ is a matching and $H-D$
has no component that is a cycle. Remove the original vertices and the
subdivision vertices for $E(H)\setminus D$, leaving a graph $G'$. In
particular the heavy subdivision vertices belong to $G'$ along with all
vertices outside the original block.

Any feedback vertex set of $G'$ extends to a feedback vertex set of $G$ by
deleting the $n=|V(H)|$ originals. Every removed non-heavy subdivision
vertex then has degree at most one. Hence $\tau(G)\le \tau(G')+n$.
The removed vertices induce $S(H-D)$, and since $D$ is a matching the degrees
in $H-D$ are two or three. The saturation construction gives
$\ell(G)\ge\ell(G')+2n$.

Thus if some component of $G'$ has an edge, and the desired strict bound holds
for every such component, then $\ell(G)\ge 2\tau(G)+1$. The other high
vertices of $G$ retain their degrees and their neighborhoods in $G'$, so this
excision preserves hypotheses on the other high intersection components.

If $G'$ is edgeless, then $D$ is empty, since any heavy subdivision vertex
would retain its exterior neighbors. If there is an exterior attachment,
choose its subdivision endpoint as $x$ in the constrained saturation
construction and append the exterior edge at $x$. The exterior endpoint was
isolated in the forest, so the resulting forest has $2n+1$ edges. If there is
no exterior attachment, the clean-block proof gives the desired strict
bound. In particular, a cubic overlap block in which each subdivision vertex
has at most one exterior neighbor can always be excised.

## Sharpness of strict local accounting

When all subdivision vertices have exactly one exterior edge, consider a
separator confined to the block whose surviving components must each be
incident with at most one exterior edge. This condition guarantees that the
surviving block contributes no cycle for any acyclic exterior; it is also
necessary when the exterior is a connected tree. If $w$ original vertices
survive, every surviving original has at most one undeleted incident
subdivision vertex. At least $2w$ incidences at surviving originals must
therefore be removed. Each subdivision deletion removes at most two such
incidences, so at least $w$ subdivision vertices must be deleted. The total
deletion count is at least $(n-w)+w=n$. Equality is achieved by deleting
every original vertex. Also $\ell(S(H))=2n$: the saturation construction
achieves $2n$, and the forest degree bound at the originals gives the upper
bound. Therefore this block can contribute neutral accounting, but the
strict surplus must come from the exterior or a forest edge across the
boundary.

If every subdivision vertex instead has at least two exterior edges, a
separator of the same kind must delete every subdivision vertex, regardless
of which originals it deletes. Its minimum cost is $|E(H)|=3n/2$, so standalone
block accounting is no longer even neutral. This is an obstruction to the
method, since it can be realized with an acyclic connected exterior: give
each subdivision vertex two distinct low neighbors and connect those low
neighbors by a common exterior vertex of $X$ to form a subdivided star.
All low neighbors then have degree two in $G$, and the overlap component
remains exactly $H$.

## General subcubic blocks and a surplus criterion

The saturation calculation extends to any finite simple subcubic graph $J$:
$$
\ell(S(J))=\sum_{v\in V(J)}\min(2,d_J(v))-c(J),
$$
where $c(J)$ counts components of $J$ that are cycles. The upper bound sums
the forest degrees at original vertices, and each cycle component forces
at least one incidence less than this sum. For the lower bound initially
choose $\min(2,d_J(v))$ incidences at each original. Break cycles containing
a vertex of degree three by the same half-edge exchange as above. A cycle
without such a vertex occupies an entire connected component, where simply
remove one half-edge.

Now let $H$ be connected of minimum degree two and maximum degree three,
while the corresponding original vertices are still cubic in $G$. Each
degree-two original has one private exterior neighbor. Form $G'$ using the
same removal rule for heavy subdivision vertices. Deleting all originals
still leaves the removed subdivision vertices as leaves or singletons, so
$\tau(G)\le\tau(G')+n$. Put
$$
\Delta=\sum_{v\in V(H)}\max(0,2-d_{H-D}(v))+c(H-D).
$$
The removed block has a linear forest of size $2n-\Delta$. Consequently any
remainder with $\ell(G')-2\tau(G')\ge\Delta+1$ suffices. In particular, if the
strict bound holds for its nontrivial components, at least $\Delta+1$ such
components suffice. This handles, for example, any branched $H$ with no
heavy centers and a remainder containing an edge.

For a branched $H$ with edgeless $G'$ there are no heavy centers. If no
shared center has an exterior neighbor, the clean-block argument applies.
Otherwise choose a shared center $x$ with an exterior neighbor $y$. A
$2n$-edge forest can be constructed that uses at most one incidence at $x$
and does not use $y$. If $x$ has an endpoint $u$ of degree two in $H$, replace
the incidence $ux$ by the edge from $u$ to its private exterior neighbor
while choosing the initial incidences. This exterior vertex belongs to $X$,
is isolated before adding that edge, and is distinct from $y\in Y$. The
resulting selected cycles avoid $u$, and each contains a degree-three
vertex at which to swap. If both endpoints of $x$ are cubic in $H$, choose
one of them, $u$, and omit the half-edge $ux$ at initialization. Break
cycles using degree-three vertices other than $u$ whenever possible. A
selected cycle with $u$ as its only degree-three vertex can be broken by
replacing one selected incidence at any of its degree-two vertices with
that vertex's private exterior edge. Only one cycle can require this
operation because the exchanges cannot create cycles, and this uses at
most one private exterior vertex. In either case append $xy$ to the
resulting forest for a strict surplus of one.

## Exact universal separator via a matching

The universal separator cost can also be computed as a finite optimization,
including for a noncubic $H$ with cubic originals. Let $D$ be the heavy
edges as before, and call an edge light if its center has exactly one
exterior neighbor, or clean if it has none. Heavy centers must all be
deleted for the universal separator condition. Choose a set $W$ of surviving
originals. Let $I(W)$ consist of the non-heavy edges with at least one
endpoint in $W$. All non-heavy centers outside $I(W)$ can be kept because
they would be isolated in the surviving block. Of the clean centers whose
edges are in $I(W)$, those with just one endpoint in $W$ can all be kept
as leaves. Denote their edge set by $L(W)$.

For the clean edges with both endpoints in $W$, choose a forest $F$ on
$W$ from those edges. Each component of $F$ must contain at most one
degree-two original of $H$, since each such original has one private
exterior edge. For this choice of $W,F$, build an auxiliary graph on the
components of $F$ that contain no degree-two original of $H$.

- A light edge with both endpoints in $W$ is available if its endpoints
  belong to two distinct auxiliary vertices. Add an edge between those
  vertices.
- A light edge with exactly one endpoint in $W$ is available if its
  endpoint belongs to an auxiliary vertex. Attach one dummy leaf to each
  auxiliary vertex for which at least one such light edge exists.

Keeping a light center with two surviving endpoints joins two components
and uses their one exterior-edge allowance. Keeping one with a single
surviving endpoint uses the one allowance of its component. A light
edge internal to a component of $F$ would create a cycle. Therefore
the maximum number of light centers that can be kept is precisely the
matching number $\nu$ of this auxiliary graph. The total minimum universal
separator cost is the minimum, over the indicated $W,F$, of
$$
n-|W|+|D|+|I(W)|-|L(W)|-|E(F)|-\nu.
$$
Every surviving block component must also be acyclic, which is ensured
by the choice of $F$ and by the matching. This formula allows arbitrary
attachments through their multiplicities at the subdivision vertices and
through the private ports of degree-two originals. It does not require the
exterior to have any specified structure.


## The forest formula with arbitrary degrees on one side

More generally, let B be any finite simple bipartite graph with parts X,Y in which each X vertex has degree at most two. Its maximum linear-forest size equals the sum over Y of min(2, degree(y)), minus the number of connected components of B that are cycles. Choose that many incident edges at each Y vertex up to its degree cap. The selected subgraph has maximum degree two. On a selected cycle containing a Y vertex of original degree at least three, replace one of its cycle edges by an unselected incident edge. The new X endpoint previously had selected degree at most one and is outside the cycle component. This exchange preserves the edge count and destroys the cycle. Any remaining cycle already fills a connected component of B, and dropping one edge there is necessary and sufficient. Isolated vertices add zero. The accompanying exhaustive checker compares the formula against direct linear-forest enumeration on the subdivisions of all 1,099 labelled simple graphs of orders one through five.
