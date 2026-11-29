# Alternating closure at order \(2\alpha-1\)

Let \(G\) have independence number \(\alpha\), order \(2\alpha-1\), and vertex connectivity \(\kappa\ge3\). Assume that every induced tree has order at most \(\kappa+2\), and that \(c(G-X)\le |X|+1\) for every vertex set \(X\). Fix any maximum stable set \(I\), put \(U=V(G)\setminus I\), and let \(B\) be the bipartite graph of cross edges between \(I\) and \(U\). A Hamilton path must alternate and start and end in \(I\), because \(|I|=|U|+1\). Every vertex of \(I\) has at least \(\kappa\) neighbors in \(B\). Every vertex of \(U\) has at most \(\kappa+1\) neighbors in \(B\), since these neighbors are the leaves of an induced star.

**Theorem. If \(\alpha\le2\kappa+1\), then \(G\) has a Hamilton path.** This covers the subrange \((3\kappa+1)/2<\alpha\le2\kappa+1\) of the stated large-\(\alpha\) child. The argument needs neither the triangle nor the connected-complement hypothesis.

## Strict Hall inequality from scattering

For every nonempty \(T\subseteq U\),
\[
|N_B(T)|\ge |T|+1.
\]
If \(N_B(T)=I\) this follows from \(|I|=|U|+1\). Otherwise put \(S=I\setminus N_B(T)\) and \(W=U\setminus T\). After deleting \(W\) from \(G\), the members of \(S\) are isolated, and the nonempty set \(T\) lies outside those singleton components. Therefore \(|S|+1\le c(G-W)\le |W|+1\), giving \(|N_B(T)|=\alpha-|S|\ge |T|+1\).

## Closure proof

Add a dummy vertex on the \(U\)-side and make it adjacent to every vertex in \(I\). The resulting bipartite graph is balanced with parts of size \(\alpha\). Add cross nonedges of degree sum at least \(\alpha+1\) until no such nonedge remains. Each addition preserves Hamiltonicity. To verify this, if a new Hamilton cycle uses the added edge \(x_1y_\alpha\), delete that edge and label its spanning path \(x_1,y_1,\ldots,x_\alpha,y_\alpha\). In the old graph, the neighbor-index sets of \(x_1\) among the \(y_i\) and of \(y_\alpha\) among the \(x_i\) have total size at least \(\alpha+1\), hence intersect. For an index in the intersection, replace the path edge \(x_i y_i\) by \(x_1 y_i,x_i y_\alpha\) to obtain an old Hamilton cycle. If a new Hamilton cycle avoids the added edge it is already old.

Define the total original row deficit
\[
D=\sum_{u\in U}(\kappa+1-d_B(u))\le(\kappa+1)(\alpha-1)-\kappa\alpha
=\alpha-\kappa-1\le\kappa.
\]
Let \(R\subseteq U\) be the rows still incomplete at the closure fixed point and let \(r=|R|\). Every original column has padded degree at least \(\kappa+1\). Thus every row in \(R\) has original degree at most \(\alpha-\kappa-1\), since any original row of larger degree would close with every missing column. Its original deficit is at least \(2\kappa+2-\alpha\ge1\), so \(r\le D\le\kappa\).

At the fixed point each column has at least \(\alpha-r\) neighbors from the complete rows. An incomplete row must have degree at most \(r\), because otherwise each of its missing edges meets the closure threshold. If its degree equals \(r\), it must see every column touched by some row of \(R\), since such a column has degree at least \(\alpha-r+1\). Yet the strict Hall inequality says that the original rows of \(R\) already touch at least \(r+1\) columns. So every incomplete row has closed degree at most \(r-1\), and its original deficit is at least \(\kappa+2-r\).

For \(1\le r\le\kappa\) the aggregate deficit would be at least
\[
r(\kappa+2-r)=\kappa+1+(r-1)(\kappa+1-r)\ge\kappa+1,
\]
contradicting \(D\le\kappa\). Therefore the closure is complete bipartite. It has a Hamilton cycle, so the padded original graph also does. Delete the dummy vertex from that cycle to obtain the alternating Hamilton path in \(G\).

## Nontrivial tight Hall sets leave a large complement

Suppose \(T\subsetneq U\) is nonempty and tight, with \(\Gamma=N_B(T)\) of size \(|T|+1\). Put \(S=I\setminus\Gamma\) and \(W=U\setminus T\), so \(|S|=|W|=s\). Then **\(s\ge2\kappa\)**.

The graph \(B[T\cup\Gamma]\) is connected: each component contains a vertex of \(T\), and strict Hall applied to the rows of each component would give a separate surplus of one column, while the total surplus is one. Thus \(H=G[T\cup\Gamma]\) is connected, and \(|\Gamma|\ge2\). No vertex of \(S\) is adjacent to \(H\). Let \(X\subseteq W\) be the vertices having a neighbor in \(H\). Deleting \(X\) separates the nonempty \(H\) and \(S\), so \(|X|\ge\kappa\).

If some \(x\in X\) has at least \(\kappa\) neighbors in \(S\), either \(x\) is complete to \(H\) or connectedness of \(H\) supplies an edge \(vw\) inside \(H\) with \(xv\) an edge and \(xw\) a nonedge. In the latter case, \(x,v,w\) and \(\kappa\) neighbors of \(x\) in \(S\) induce a tree on \(\kappa+3\) vertices. In the former case, \(x\) sees at least \(\kappa+2\) vertices of the stable set \(S\cup\Gamma\), giving the same contradiction by a star. Thus every member of \(X\) has at most \(\kappa-1\) neighbors in \(S\). Summing the degrees between \(S\) and \(W\) gives
\[
\kappa s\le(\kappa-1)|X|+(\kappa+1)(s-|X|),
\]
so \(s\ge2|X|\ge2\kappa\). In particular, when \(\alpha\le2\kappa+1\), every nonempty proper row set has at least two more neighbors than rows.

## A constraint when \(\alpha>2\kappa\)

Call an unordered pair of distinct vertices of \(U\) separated if it is a nonedge in \(G\) and the two stable neighborhoods in \(I\) are disjoint. A pair that is not separated has stable-neighborhood symmetric difference at most \(\kappa\). If its vertices are adjacent, the two centers plus all their private stable neighbors induce a tree. If they are nonadjacent but share an \(I\)-neighbor, add one shared neighbor as the link between centers and attach all private stable neighbors, giving the stronger bound \(\kappa-1\). A separated pair has symmetric difference at most \(2\kappa+2\) by the star bound.

Write \(m=|U|=\alpha-1\), let \(E\) be the number of cross edges, and let \(b\) be the number of separated pairs. The sum of all pairwise symmetric differences, counted by columns \(i\in I\), is
\[
\sum_{i\in I} d_B(i)(m-d_B(i))
\ \ge\ \kappa(\alpha m-E)
\ \ge\ \kappa m(\alpha-\kappa-1).
\]
The pair bounds give an upper bound of \(\kappa\binom m2+(\kappa+2)b\). Therefore
\[
b\ \ge\ \frac{\kappa(\alpha-1)(\alpha-2\kappa)}{2(\kappa+2)}.
\]
In particular the remaining range \(\alpha\ge2\kappa+2\) contains separated pairs. When a separated pair \(x,y\) has a common neighbor \(z\in U\), the induced path \(x,z,y\) can be extended by every vertex in \((N_I(x)\cup N_I(y))\setminus N_I(z)\) as a leaf. Thus \(d_B(x)+d_B(y)\le2\kappa\). A separated pair with larger combined stable degree is at distance at least three in \(G\).

## Limits of the strategy

Scattering, strict Hall, and the other target hypotheses except the tree bound do not suffice. Take \(U\) to be a six-vertex clique and \(I=\{0,1,2,3,4,5,6\}\) stable. Give three rows the neighborhoods \(\{0,1\},\{0,2\},\{0,3\}\). Give the other three each the neighborhood \(I\setminus\{0\}\). The order is \(13=2\alpha-1\), \(\alpha=7\), and the connectivity is three. The complement is connected because \(I\) is a clique there and every row misses a column in \(G\). The graph contains a triangle. It satisfies the deletion inequality, as the checker verifies over every deletion. It cannot have an alternating path since the three degree-two rows would force three path edges at stable vertex \(0\). The three large rows violate the induced-tree bound by their stars. This is a counterexample to the strategy of replacing the tree bound with strict Hall, with no implication against the graph conjecture.

At \(\alpha=2\kappa+2\), the degree inequalities and strict Hall alone need not start the closure. To see this, use cyclic consecutive neighborhoods of length \(\kappa\) on a balanced bipartite graph with \(\alpha\) rows, then remove one row and restore its \(\kappa\) column incidences using \(\kappa\) different rows that previously missed the corresponding column. This is possible by Hall's theorem because each affected column has \(\kappa+2\) eligible surviving rows and there are only \(\kappa\) affected columns. All columns now have degree \(\kappa\), and rows have degree \(\kappa\) or \(\kappa+1\). Strict Hall holds because cyclic neighboring columns contain both the set of row indices and its cyclic shift by one, and a nonempty proper set of row indices differs from its shift. After padding, any nonedge has degree sum at most \(2\kappa+2=\alpha\), so closure adds nothing. The example can have a Hamilton path, and the construction gives no assertion that the full tree bound holds. The proof above uses the tree hypothesis only through the induced star bound. The additional induced-tree constraints remain available for the larger range.

The local comparison is to the small-\(\alpha\) branch reported for merged reduction #49975 and the scattering input isolated by #5270. The fork's earlier bipartite case uses a degree-sum closure after an order bound on both bipartite parts. Here the bipartite subgraph need not preserve \(\kappa\)-minimum degree on the smaller side, and the row-deficit argument is the additional step. The split-graph results use the clique structure and cover distinct cases.
