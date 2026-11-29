# A characteristic-two obstruction to curve capture

The geometric hypotheses of `Erdos101.erdos_101.R1.H1.R1.H1.R2.H2.R3.H3` admit a family over finite fields with $s=65536$, $C=4$, and unbounded $n$. The family satisfies the separated sixteen-color condition exactly. Every nonzero polynomial of fixed degree $d$ meets at most $(d/4)\sqrt n$ points of the entire configuration once $n$ is large enough. This rules out a proof of H3 that applies uniformly to affine planes over arbitrary fields. The real-plane statement remains open. [Original reduction](https://github.com/lefttosolve2/open-math-agents/pull/47314/files)

## The ambient points and anchors

Take an even integer $t\ge2$, $q=4^{2t}$, $k=4^{t-1}$, and $n=q$. Identify $\mathbb F_4$ with the subfield of $F=\mathbb F_q$. Write

$$
\Phi(x)=(x,x^k), \qquad T=V=\Phi(F).
$$

The map $\Phi$ is injective and $\mathbb F_4$-linear. For distinct $x,y\in F$, membership of $\Phi(z)$ on the $F$-line through $\Phi(x),\Phi(y)$ is equivalent to

$$
z=x+\lambda(y-x),\qquad \lambda^k=\lambda.
$$

Indeed the first coordinate determines $\lambda$, and Frobenius additivity reduces the second-coordinate equation to $\lambda^k(y-x)^k=\lambda(y-x)^k$. Since $\gcd(2t,t-1)=1$, the fixed field of $\lambda\mapsto\lambda^{4^{t-1}}$ in $F$ is $\mathbb F_4$. Consequently every $F$-line containing two $T$-points contains exactly four. Its $T$-points are the images of one affine $\mathbb F_4$-line in the parameter space $F$.

Decompose $F=U_0\oplus U_1$ over $\mathbb F_4$, with each $U_i$ of dimension $t$. Take $B=\Phi(U_0\cup U_1)$. Then

$$
|B|=2\cdot4^t-1=2\sqrt q-1,\qquad |B|^2<4q.
$$

Write $\mathbb F_4=\{0,1,\omega,\omega^2\}$. For $p=\Phi(u+v)\in T\setminus B$, with $u\in U_0\setminus\{0\}$ and $v\in U_1\setminus\{0\}$, define

$$
W(p)=\{\Phi(\omega u),\Phi(\omega^2u),\Phi(\omega v),\Phi(\omega^2v)\}.
$$

For $\lambda\in\{\omega,\omega^2\}$ one has $\lambda(u/\lambda)+(1-\lambda)(v/(1-\lambda))=u+v$. The two choices of $\lambda$ give two generating secants with four distinct endpoints. A line joining a nonzero element of $U_0$ to a nonzero element of $U_1$ meets each summand only at the indicated endpoint in the parameter space. The two different $U_0$-endpoints therefore give distinct secants. All other values of $W$ can be assigned arbitrarily.

## Colors and separation

For $i=0,1$, choose two independent $\mathbb F_4$-linear forms $\alpha_i,\beta_i$ on $U_i$. Set

$$
S=\{u+v:\ u\in U_0,\ v\in U_1,\ \alpha_0(u)=\alpha_1(v)=1,\ \beta_0(u)=\beta_1(v)\}.
$$

The three affine equations are independent, so $S$ has cardinality $q/64$. On $S$, the role $r(u+v)=\beta_0(u)=\beta_1(v)$ takes values in $\mathbb F_4$, which we identify with the four role labels. Its linear part on the translation space $D$ of $S$ is surjective. For example, each summand can independently realize prescribed values of its two forms.

For $a\in U_i$ with $\alpha_i(a)\in\{\omega,\omega^2\}$, give $\Phi(a)$ the color

$$
\chi(\Phi(a))=\begin{cases}
(\beta_i(a)/\alpha_i(a),2i),&\alpha_i(a)=\omega,\\
(\beta_i(a)/\alpha_i(a),2i+1),&\alpha_i(a)=\omega^2.
\end{cases}
$$

Assign arbitrary colors elsewhere. Each $p=\Phi(x)$ with $x\in S$ has exactly the four witness colors $(r(x),j)$ for $j\in\{0,1,2,3\}$. Let $G$ be the $F$-lines corresponding to affine $\mathbb F_4$-lines in $S$ whose direction $d\in D\setminus\{0\}$ satisfies $r_{\rm lin}(d)\ne0$, where $r_{\rm lin}$ is the linear part of $r$. Each such line has exactly one point of each role and all four points are outside $B$.

For two distinct parameter points $x=u+v$ and $y=u'+v'$ on a chosen line, both $u,u'$ and $v,v'$ are nonproportional over $\mathbb F_4$. Their respective $\alpha_i$-values equal $1$, and their $\beta_i$-values differ. A join between two $U_i$-witnesses of $\Phi(x)$ has parameter line $\mathbb F_4u$ or $\mathbb F_4v$. It contains no witness of $\Phi(y)$. The parameter line for a mixed witness pair meets the summands only in its endpoints, neither of which is a witness of $\Phi(y)$. Repeating one anchor in a pair gives a singleton and the witness sets are disjoint. The description of all $T$-points on secants transfers this separation to the $F$-plane.

For comparison, the generic conflict deletion also works on these anchors. A nonzero anchor in $\Phi(U_i)$ appears in exactly $2(|U_{1-i}|-1)$ witness sets, because the corresponding component of its point has two possible values and the other component is arbitrary and nonzero. The zero anchor appears in none. More generally, the four-point cap gives a bound of $2(|B|-1)$ witness sets containing a fixed anchor $z$ by charging each occurrence to the other anchor on its generating secant at $z$. Each of the six joins of distinct members of $W(p)$ contains at most four anchors and together they include $W(p)$. For each $p$, at most $48(|B|-1)$ other points $q'$ have a witness on one of these joins. An ordered conflicting pair determines at most one line, giving at most $48n(|B|-1)$ conflicting lines. At most $|B|(n-1)/3$ four-point lines meet $B$. The explicit coloring above avoids these deletions.

## Checking the numerical hypotheses

The nonzero values of $r_{\rm lin}$ are attained by $3|D|/4$ vectors, with three nonzero vectors per eligible direction. Thus there are $|S|/4$ eligible directions and $|S|/4$ affine lines per direction. Every $p\in\Phi(S)$ is on $|S|/4=q/256$ lines of $G$. All other points have $G$-degree zero. In particular

$$
|G|=\frac{|S|^2}{16}=\frac{q^2}{65536}.
$$

Take $V_{\mathrm{hi}}=\Phi(S)$, $G_{\mathrm{hi}}=G$, $s=65536$, and $C=4$. The marking $V=T$ marks all four points of every $G$-line. Then $s|G|=q^2$, $s|V_{\mathrm{hi}}|=1024q\ge2q$, $3s|G_{\mathrm{hi}}|=3q^2\ge2q^2$, and $s\deg_G(p)=256q\ge q$ at every point of $V_{\mathrm{hi}}$. The dense line family meets the core by construction. The energy is

$$
s^2\sum_{p\in V}\deg_G(p)^2
=s^2\frac{q}{64}\left(\frac{q}{256}\right)^2
=1024q^3\ge9q^3.
$$

## Polynomials

For $P\in F[X,Y]\setminus\{0\}$ of total degree at most $d<k$, the map $X^iY^j\mapsto X^{i+kj}$ sends its monomials to different monomials. Indeed $0\le i\le d<k$, so the quotient and remainder upon division by $k$ recover $j$ and $i$. Hence $P(X,X^k)$ is nonzero with degree at most $dk=(d/4)\sqrt q$, giving the same upper bound on its number of zeros in $F$. For any fixed $d,c>0$ and any proposed $N$, take $t$ even and large enough that $q\ge N$, $d<k$, and $(d/4)\sqrt q<cq$. The conclusion of the finite-field analogue then fails even on $V=T$. In fact, any curve capturing $cq$ points has degree at least $\min(1/4,4c)\sqrt q$. The graph equation $Y-X^k=0$ captures all of $T$ at degree $\sqrt q/4$.

The examples also work inside the single algebraically closed field $\overline{\mathbb F}_2$. Over an extension of $F$, the line through two original points is the extension of the unique $F$-line through them, with identical incidences on $T$. The monomial calculation and root bound hold for polynomials with coefficients in the extension.

## Reproduction

Run `python3 verify_finite_field.py` from this directory. The script uses exact binary-polynomial arithmetic and checks the fixed field, anchors, witness colors, selected lines, separation, cardinalities, energy, and all secant fibers at $t=2$. The argument above proves the unbounded family. The script also runs at $t=4$ with a deterministic sample of the geometric checks.

Run `python3 independent_q256.py` for an independent incidence audit at $q=256$. It checks the secant slopes, enumerates the points of each selected line directly, and verifies witness generation, colors, separation, and the H3 counting inequalities.
