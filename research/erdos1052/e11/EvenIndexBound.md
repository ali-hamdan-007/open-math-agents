# A uniform bound for all even Fermat indices in paired-source H2

**Theorem.** Under the precise hypotheses of the paired-source H2, an even index satisfies $k<2^{56}$. The primality of the proposed Fermat number is unnecessary for this even-index conclusion. The proof uses exact rational finite-tree certificates; it has not been formalized in Lean.

Write $X=2^a+1$, where $a=2^k-1$, and let $Q$ be the published normalized simple-prime support. Its prime factors exclude $3,7,17,67,83,331,661$ and include $5,11,19,31$. Its equation is

$$
X\,8192\prod_{r\in Q}(r+1)=2^{a+1}6561\prod_{r\in Q}r.
$$

Each ordinary prime dividing $X$ or a successor $r+1$ belongs to $Q$. Such primes have just one supplier, appear only to the first power on the left, and cannot simultaneously divide the source and a successor. Each source prime is 1 or 3 modulo eight by the published square-root-of-minus-two result. Call an ordinary prime negative if it is 2 modulo three. It consumes at least one ternary valuation unit.

## The even budget and the clipped supports

As $4\nmid k$ and $6\nmid k$, $3\parallel a$. Indeed $k\equiv2,4\pmod6$ gives $2^k-1\equiv3,6\pmod9$. Put $a=3u$ with $u$ odd and prime to 3. Then $v_3(X)=2$; for example, $a\equiv3,15\pmod{18}$ gives $2^a+1\equiv9,18\pmod{27}$ respectively. There are exactly six ternary successor units in $Q$.

Delete any set $D$ of at most four distinct binary-source primes of size at least $2^{55}$, while retaining $5,11,19,31$. Write $T=Q\setminus D$. It is closed under ordinary successor factors, since no binary-source prime can also be a successor factor. It inherits ordinary primality, squarefreeness, unique suppliers and the fixed bans. Put $P(T)=\prod_{p\in T}(1+1/p)$ and $R=6561/4096$. Exact normalization gives

$$
P(T)=\frac{R}{(1+2^{-a})\prod_{p\in D}(1+1/p)}.
$$

For $x_i\ge0$, $1-\prod(1+x_i)^{-1}\le\sum x_i$, by applying $1-\prod(1-y_i)\le\sum y_i$ to $y_i=x_i/(1+x_i)$. As $a\ge55$ and $R<2$, the positive gap $R-P(T)$ is at most $10/2^{55}<2^{-50}$. Deleting two negative sources leaves ternary cost at most four. The first assertion below then forces $23\in Q$.

Only the following finite-tree statements are used. Each assumes the clipped support predicates just listed and the window $R-2^{-50}\le P(T)\le R+2^{-50}$.

| Extra assumption | Conclusion | Full search nodes | Strict upper-bound leaves |
|---|---|---:|---:|
| Successor cost at most 4 | $23\in T$ | 125 | 63 |
| Successor cost at most 3 | $43\in T$ | 23 | 12 |
| Cost at most 4 and $23\in T$ | Some remaining successor is divisible by 11 or by 23 | 39 | 20 |

The complete checker is [verify_even_support.py](verify_even_support.py). The finite-tree proof is described below. The checks require only Python's standard library.

## Two distinct payments per prime divisor of the odd cofactor

For every prime $q\mid u$, $q\ge5$. The ordinary source has the following two disjoint factors:

$$
A_q=(2^q+1)/3,\qquad C_q=(2^{2q}-2^q+1)/3.
$$

Both divide $X$ because $3q\mid a$ with odd quotient. Both are prime to three: $2^q\equiv2$ or 5 modulo 9 gives $2^{2q}-2^q+1\equiv3\pmod9$, and $2^q+1$ is 3 or 6 modulo 9. Both normalized factors are 3 modulo eight.

A prime divisor of $A_q$ has multiplicative order $q$ for $-2$, since that order divides $q$ and order one would force the prime to be 3. A prime divisor $r$ of $C_q$ has order exactly $3q$ for $-2$. Indeed, modulo $r$, $x=(-2)^q$ satisfies $x^2+x+1=0$. Hence $x^3=1$ but $x\ne1$, since otherwise $r=3$. The order of $-2$ thus divides $3q$ without dividing $q$. Order 3 would give $r\mid(-2)^3-1=-9$, also impossible. Distinct $q$ and different factor types therefore use disjoint sets of source primes. In particular each $C_q$ consists entirely of primes one modulo three.

Each factor supplies a distinct negative prime as follows:

- If $A_q$ contains a negative prime, take that binary-source prime directly. If its residue is one modulo three and any negative prime occurs, there are at least two distinct such primes, since ordinary source factors are simple.
- Otherwise all primes of $A_q$ are one modulo three. The same always holds for $C_q$. Since each factor is 3 modulo eight and its primes are 1 or 3 modulo eight, it contains a source prime $r\equiv19\pmod{24}$. The odd integer $(r+1)/4\equiv2\pmod3$ has a negative prime divisor. Take it as an indirect payment.

Direct payments cannot coincide for distinct factors by the order computation. Indirect payments cannot coincide for distinct factors because their supplying source primes are distinct and ordinary suppliers are unique. A direct payment cannot also be an indirect one, by binary-source separation.

None of these payments can be 5. A direct 5 is impossible at odd $a$. For an indirect 5 its supplier would have to equal 19, which already supplies 5. The order of $-2$ modulo 19 is 9, whereas our orders are $q$ and $3q$ for $q\ge5$. Likewise no supplier selected from these factors can equal 43 unless $q=7$ and it comes from $A_q$. That case is impossible for even $k$ since $7\mid a$ would give $3\mid k$ (2 has order three modulo 7).

Therefore at least two of the five available units besides 5 are used for each distinct prime divisor of $u$. In particular $u$ has at most two distinct prime divisors.

## Ruling out every composite odd half-index

Write $k=2h$. Then $h$ is odd, $3\nmid h$, and $h>1$. Suppose that $h$ is composite. Let $p$ be its largest prime divisor and write $h=pv$ with odd $v>1$ and $p\ge5$. The integer $u$ is the product of four pairwise coprime integers greater than one:
$$
2^p-1,\quad (2^h-1)/(2^p-1),\quad
(2^p+1)/3,\quad (2^h+1)/(2^p+1).
$$
Opposite-sign blocks are coprime since $2^h-1$ and $2^h+1$ are odd with difference two. Within the first sign, reduction of the geometric sum modulo a prime $r\mid 2^p-1$ gives the quotient congruent to $v$. Such $r$ has order $p$ for 2 and exceeds $p$; it cannot divide $v$ by maximality of $p$. Within the positive sign, a prime $r\mid(2^p+1)/3$ is not 3, since $p\ne3$ is prime. It has order $2p$ for 2 and again exceeds $p$. Reducing the alternating sum defining $(2^h+1)/(2^p+1)$ at $2^p\equiv-1\pmod r$ gives $v$, so these blocks are coprime as well. All four divide $u$ and are therefore prime to three. They require four distinct ordinary prime divisors, contradicting the bound of two. This excludes composite $h$ directly, without using the primitive-divisor theorem or any prior index-shape classification.

It remains to exclude $k=2p$ for $p\ge2^{55}$. In this case
$$
u=U_- U_+,\qquad U_-=2^p-1,\qquad U_+=(2^p+1)/3.
$$
These are coprime integers greater than one and prime to three. Thus each is a power of a single prime, and their primes are different. Neither is a square, because their residues modulo eight are 7 and 3 respectively.

Every negative ordinary source prime $r$ is greater than $p$. The order of $-2$ modulo $r$ is a nontrivial odd divisor of $a$ and prime to 3 because $3\nmid r-1$. It has a prime divisor $q\ge5$. The order of 2 modulo $q$ divides $2p$ but cannot be 1 or 2, since $q\ge5$. Hence $p\le q-1$ and $q\le r-1$. The same inequality $r>p$ holds for every supplier selected from an $A_q$ or $C_q$, since its order is divisible by $q$.

## Case $p\equiv2\pmod3$

Here $k\equiv4\pmod6$ and $X/9\equiv2\pmod3$. All ordinary binary-source factors are simple. As the hypothesis gives two distinct negative binary roots, the parity of their full count forces at least three. They all exceed $p\ge2^{55}$. Deleting three negative source primes leaves cost at most three; the certified tree forces 43 into the remaining support.

The three given-or-forced negative binary roots and $5,11,23$ exhaust all six paying slots. All are distinct: $5$ cannot be an odd-exponent binary source; $11$ would require $5\mid a$, hence $4\mid k$; and the order of 2 modulo 23 is odd. Every $C_q$ for the two different prime divisors of $u$ supplies a distinct indirect payer. These payers cannot be binary-source primes or 5. They also cannot be 11, since 43 already supplies 11, while no $C_q$ supplier can be 43. This leaves only 23 to accommodate two distinct payments, a contradiction.

## Case $p\equiv1\pmod3$

Both $U_-$ and $U_+$ are one modulo three; for $U_+$ use $p\equiv1\pmod6$ to obtain $2^p+1\equiv3\pmod9$. Because each is a nonsquare prime power, its underlying prime $q$ is also one modulo three. For both of these $q$, $A_q\equiv1\pmod3$. If $A_q$ contains a negative prime it therefore contains a pair of distinct negative binary roots.

The two $C_q$ supply two distinct indirect payments. If neither $A_q$ contains a negative prime, there are four indirect payments in addition to the two given negative binary roots. This exceeds the five slots apart from 5. If both $A_q$ contain negative primes, there are at least four direct and two indirect payments, again too many. Thus exactly one $A_q$ contains a negative pair; the other $A_q$ and the two $C_q$ supply three indirect payments. The five slots apart from 5 are now exhausted.

Both 11 and 23 belong to $Q$ and neither can be a binary source, by the preceding order checks. They must be among the three indirect payers. Their suppliers are distinct positive binary roots, each greater than $p$. Delete these two positive suppliers and the two negative binary roots. The remaining $T$ retains $5,11,19,23,31$ (all the deleted vertices exceed $2^{55}$), lies in the required abundance window, and has cost at most four. Uniqueness prevents any remaining $r+1$ from being divisible by 11 or by 23. This contradicts the last 39-node certificate.

These cases establish $p<2^{55}$ and $k=2p<2^{56}$. The potentially unbounded indices in H2 are now odd.


## Why the finite exclusion trees are exhaustive

At a search node, $K\subseteq T$ is the set of established members and $L$ is a lower bound for every untested vertex. Initially $K=\{5,11,19,31\}$; the last tree also includes 23. The product $r=P(K)$ and remaining ternary cost $t$ are computed exactly. If another prime $p$ occurs, $r(1+1/p)\le R+2^{-50}$ increases $L$ to at least $\lceil r/(R+2^{-50}-r)\rceil$. The code handles an already excessive product or cost directly.

For each $p\in T\setminus K$ with an ordinary successor factor $q$ in $T\setminus K$, choose one such $q$ as a child. Each child has at most one parent by uniqueness; it is strictly smaller, so this selected graph is a disjoint collection of finite chains. Let $b(x)=(x+1)/(x-1)$. A chain ending at its smallest vertex $x$ has total abundance at most $b(x)$: the next larger prime $y$ has $y+1$ an even multiple of $x$, hence $y\ge2x-1$, and $(1+1/x)b(2x-1)=b(x)$. This is the chain bound behind the published lemma `E5RemainderLeaves.multi_remainder`.

For each smallest chain vertex $x$, closure and ordinary squarefreeness give
$$
x+1=2^e3^j\prod_{q\in W} q,\qquad e\ge1,\quad 0\le j\le t.
$$
Here $W$ is a subset of the open vertices of $K$ (vertices not dividing any known successor). In the last tree, 11 and 23 are omitted from this pool because no remaining successor may supply them. For $W\ne\varnothing$ assign the chain to the least member of $W$; no open vertex can serve two chains by uniqueness. For $W=\varnothing$ and $j>0$ there are at most $t$ such chains. For $W=\varnothing$ and $j=0$ the endpoint is a Mersenne prime.

The checker enumerates the displayed form through $10^7$ and tests primality by trial division. For each nonempty-$W$ group it uses $b(x_{\min})$, with the bound $b(\max(L,10^7+1))$ allowed for all unlisted endpoints. For the empty-$W$ positive-cost group it uses the analogous best cap to the power $t$. It multiplies the caps of all individually eligible Mersenne endpoints below the cutoff. For the rest let $m$ be the first power of two strictly greater than $\max(L,10^7+1)$. All unlisted Mersenne denominators $x+1$ are at least $m$. The product of their caps is at most $m/(m-4)$, since $b(2^e-1)=1/(1-2/2^e)$ and the corresponding geometric sum of $2/2^e$ is $4/m$. These overestimates apply whether or not all eligible chains coexist.

If the product of all caps times $P(K)$ lies strictly below $R-2^{-50}$, the node is impossible. Otherwise the least remaining vertex, if any, must have all its ordinary successor factors in $K$. Thus it appears among the enumerated endpoint forms if it is below the cutoff. The checker branches on the least enumerated candidate $x$, once with $x$ included and once with $x$ excluded, updating the lower bound to $x+1$ in both children. An unclosed node without such a candidate raises an error; it is never silently accepted. The reported runs have only strict upper-bound terminal nodes. The arithmetic uses rational numbers throughout; the finite cutoff has no bearing on the sizes of unenumerated true primes.
