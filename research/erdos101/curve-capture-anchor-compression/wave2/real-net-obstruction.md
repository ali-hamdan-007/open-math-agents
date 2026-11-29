# A real obstruction inside the selected finite-field lines

For every even $t\ge4$, the finite-field construction contains 16 selected lines on 16 points that cannot have the same incidences in the real plane. The configuration uses only lines of $G$.

Let $D$ be the translation space of $S$ and $r_{\rm lin}:D\to\mathbb F_4$ the linear part of its role function. Choose $x_0\in S$, $d_0\in D$ with $r_{\rm lin}(d_0)=1$, and $d_1\ne0$ in the kernel of $r_{\rm lin}$. These choices exist because $r_{\rm lin}$ is onto and $\dim_{\mathbb F_4}D=2t-3$. The affine plane

$$
A=x_0+\operatorname{span}_{\mathbb F_4}(d_0,d_1)
$$

has sixteen points. Exactly four of its directions have nonzero role increment. They are $\mathbb F_4(d_0+a d_1)$ for $a\in\mathbb F_4$. Each direction gives a class of four affine lines of $A$, all of which give lines of $G$ under the map $\Phi$. Distinct directions give distinct lines, since the complete intersection of any such ambient line with $T$ is the image of its four parameter points.

Each pair of lines from different classes meets at a designated point of $A$. Each point of $A$ lies on exactly one line of each class. Two lines from the same class have disjoint designated point sets.

Suppose sixteen distinct real points have all these collinearities and no five collinear. Each designated real line has exactly its prescribed four points among the sixteen. Distinct prescribed lines have at most one point in common, so they cannot coincide in the real realization. After projective completion, every pair from different classes still meets at its designated point. Each such point is on exactly one line of each class. The intersection of any pair in the same class is outside the designated points, including when the lines are parallel and meet at infinity. These are the conditions for a $(4,4)$-net in Definition 2.1 of Torielli and Yoshinaga. Their Theorem 5.2 rules out all real projective 4-nets. [Torielli and Yoshinaga, *Resonant bands, Aomoto complex, and real 4-nets*, Journal of Singularities 11 (2015), 33–51](https://doi.org/10.5427/jsing.2015.11b)

Quadratic density and pair uniqueness permit hypergraphs that avoid this net. Take the four role classes $\{(i,j):1\le j\le m\}$ for $i=0,1,2,3$, and use the four-point edges on the lines $y=a+bx$ for integer $1\le a\le\lfloor m/2\rfloor$ and $1\le b\le\lfloor m/6\rfloor$. The resulting four-partite hypergraph has $\Theta(m^2)$ edges and at most one edge through a pair of points. On each chosen line, the four prescribed points exhaust its intersection with the four classes. A $(4,4)$-net in this hypergraph would therefore give a real line arrangement supporting a 4-net. The four vertical role lines violate H3's ambient no-five hypothesis.
