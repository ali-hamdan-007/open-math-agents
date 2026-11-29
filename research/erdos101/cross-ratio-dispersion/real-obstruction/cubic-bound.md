# Dense affine label patterns and real 3-nets

Let \(q\in\{3,4\}\), \(V=\mathbb F_q^m\), and \(Q=|V|\). Let \(S\subseteq V\) have an injective labeling \(p:S\to\mathbb R^2\) whose image is five-free. Call a parameter line retained if it has at least three labels in \(S\) with collinear images. As \(m\to\infty\), the number of retained lines is \(o(Q^2)\), uniformly over such labelings.

Choose nonzero \(\alpha,\beta\in\mathbb F_q\) with \(\alpha+\beta=1\): take both equal to \(-1\) for \(q=3\), and take \((\omega^2,\omega)\) for \(q=4\), where \(\omega^2+\omega+1=0\). Form the ordered-pair set
\[
 \mathcal E=\{(x,y):x,y,z=\alpha x+\beta y\in S,\ x\ne y,\ p(x),p(y),p(z)\text{ collinear}\}.
\]
For \(q=3\), each retained line contributes all six ordered pairs of its three points. For \(q=4\), choose three distinct collinear images on a retained line. For each unordered pair of their labels, swapping its orientation exchanges the two remaining labels on the line as candidates for \(z\), so exactly one orientation gives the chosen third label. Each retained line therefore contributes at least three pairs. Different lines cannot contribute the same pair.

Suppose \(|\mathcal E|\ge\epsilon Q^2\) for some fixed \(\epsilon>0\) and arbitrarily large \(m\). Regard \(V\times V\) as the word space \((\mathbb F_q^2)^m\). The multidimensional density Hales–Jewett theorem yields a combinatorial subspace in \(\mathcal E\) of dimension \(r=3\) when \(q=3\), or \(r=2\) when \(q=4\). On each of \(r\) nonempty, disjoint variable blocks one may independently assign a single alphabet symbol, and the coordinates outside the blocks are fixed. If \(U\le V\) is spanned over \(\mathbb F_q\) by the block indicators, then the subspace is exactly \((a+U)\times(b+U)\). Indeed, each alphabet symbol comprises an independent scalar for each factor. The absence of diagonal pairs forces \(a+U\) and \(b+U\) disjoint. Also \(c=\alpha a+\beta b\) satisfies \(c-a=\beta(b-a)\) and \(c-b=\alpha(a-b)\), so \(c+U\) is distinct from both cosets. The theorem used here is [D. H. J. Polymath, “A new proof of the density Hales–Jewett theorem,” Ann. of Math. 175 (2012), Theorem 1.6](https://annals.math.princeton.edu/2012/175-3/p06).

The three cosets lie in \(S\), and their images admit the parametrizations
\[
 A(u)=p(a+\alpha^{-1}u),\qquad B(v)=p(b+\beta^{-1}v),\qquad C(w)=p(c+w)
 \quad (u,v,w\in U).
\]
By the definition of \(\mathcal E\), \(A(u),B(v),C(u+v)\) are collinear for every \(u,v\). Each line meeting two image components therefore meets all three, since any two entries determine a third by addition or subtraction. If the line through \(A(u),B(v),C(u+v)\) contains another \(A(u')\), then it also contains the distinct point \(C(u'+v)\), giving five collinear points. An extra \(B(v')\) is excluded the same way. If there is an extra \(C(w')\), the points \(A(u)\) and \(C(w')\) force the additional point \(B(w'-u)\). Thus every line meeting two components meets each component in exactly one point.

These three real point sets give a dual 3-net in the complex projective plane realizing the additive group of \(U\). The groups for \(q=3,4\) are respectively \((\mathbb Z/3)^3\) and \((\mathbb Z/2)^4\). The characteristic-zero classification requires an abelian realized group to be cyclic or the product of two cyclic groups, excluding both. See [Korchmáros, Nagy and Pace, “3-nets realizing a group in a projective plane,” Theorem 1.1](https://arxiv.org/abs/1104.4439). Therefore \(|\mathcal E|=o(Q^2)\) and the claimed bound follows.

This applies to the precise twelve-anchor constructions because each chosen carrier is a parameter line and its three witnesses use distinct parameter points. The proof allows any choice of the three points on a characteristic-two line. It also permits deleting source points and ignores the anchor incidence restrictions, so preserving \(\Omega(Q^2)\) prescribed carriers remains impossible after such deletions. The construction's padding gives \(n=\Theta_C(Q)\) for fixed \(C>0\). A real witness system without the finite-field labels has no corresponding pair set in a word space. Curve capture for arbitrary real witnesses would require an additional structural step that produces usable labels or another incidence constraint.

## Polynomial decay for cubic labelings

For comparison, the following shorter argument gives a rate under an additional cubic hypothesis. Let \(V=\mathbb F_3^m\), let \(G\) be an abelian group with \(|G[3]|=b<\infty\), and let \(f:S\to G\) be injective on \(S\subseteq V\), \(|S|=s\). For any fixed \(\kappa\in G\), the number of distinct unordered parameter triples satisfying
\[
 x+y+z=0,\qquad f(x)+f(y)+f(z)=\kappa
\]
is \(O(b^{1/16}s^{31/16})\).

Write \(\Gamma=\{(x,f(x)):x\in S\}\), \(u=(0,\kappa)\), and let \(\eta\) denote the fraction of ordered pairs of \(\Gamma\) whose sum belongs to \(u-\Gamma\). Each qualifying distinct unordered triple contributes six pairs. If \(\eta>0\), the graph form of Balog–Szemerédi–Gowers applied to these pairs gives \(A,B\subseteq\Gamma\) with \(|A|,|B|\gg\eta s\) and \(|A+B|\ll\eta^{-4}s\). Plünnecke then gives nonempty \(X\subseteq A\) with \(|X+B+B+B|\ll\eta^{-15}|X|\). This is the restricted-sum argument used in Claim 2 of Proposition 1.4 of [Sanders, “Approximate homomorphisms between the Boolean cube and groups of prime order,” Online J. Anal. Comb. 13 (2018)](https://combinatorialpress.com/article/ojac/vol13/170.pdf). The application only requires the restricted sum set to have at most \(s\) elements, which holds for \(u-\Gamma\).

Write \(3\cdot B=\{3z:z\in B\}\) for dilation. This set has first coordinate zero and at least \(|B|/b\) elements, since \(f\) is injective and each tripling fiber in \(G\) has at most \(b\) elements. Translates of \(3\cdot B\) by different elements of \(X\) are disjoint by their first coordinates. Hence
\[
 |X|\cdot |B|/b\le |X+3\cdot B|\le |X+B+B+B|\ll\eta^{-15}|X|,
\]
so \(\eta^{16}s\ll b\), as desired.

On a smooth real plane cubic, choose a flex as origin and use the collinearity group law. The same law holds on the smooth real locus of an irreducible nodal, acnodal or cuspidal cubic. The possible groups are \(\mathbb R/\mathbb Z\), \((\mathbb R/\mathbb Z)\times\mathbb Z/2\) for the smooth case, \(\mathbb R\times\mathbb Z/2\) for the real split node, \(\mathbb R/\mathbb Z\) for the acnode, and \(\mathbb R\) for the cusp. Each has at most three 3-torsion points. See [Green and Tao, “On sets defining few ordinary lines,” Section 2 and Theorem 2.5](https://arxiv.org/abs/1208.4714). There is at most one singular point on an irreducible cubic, and it occurs in at most \((Q-1)/2\) parameter triples. Thus when all labels are on an irreducible cubic, \(O(Q^{31/16})\) triples survive. If all but \(s_0\) labels lie on the cubic, the bound becomes \(O(Q^{31/16}+s_0Q)\).

The same asymptotic conclusion holds when a possibly reducible cubic contains all but \(o(Q)\) labels in a five-free real set. Its real line components contain at most four labels apiece. After discarding labels on such components, a degree-two component cannot contain three distinct collinear points. Over the real numbers, a reducible cubic has a real line factor, so this exhausts the proper factorization cases. Green–Tao's Corollary 1.6 supplies cubic concentration under at most \(Q(\log\log Q)^c\) ordinary lines for a sufficiently small \(c>0\). A positive quadratic number of chosen carrier triples supplies no such ordinary-line bound by pair counting. The full \(o(Q^2)\) statement for affine labelings above instead uses the 3-net obstruction.
