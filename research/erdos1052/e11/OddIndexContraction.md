# Odd indices are prime or prime squares

Let $k>59$ be an odd index in paired-source H2 and write $a=2^k-1$, so
$3\nmid a$ and $a$ is odd. The full normalized equation gives a ternary
successor cost of seven: its right side has valuation eight, and
$2^a+1\equiv3\pmod9$ because $a\equiv1\pmod6$. There are at most seven
distinct negative ordinary vertices, where negative means two modulo three.
One unit is reserved by $5\in Q$.

For each nonempty squarefree divisor $d>1$ of $a$ consider the ordinary
binary-source block $B_d=\Phi_{2d}(2)$. The product of all blocks over
all divisors of $a$, including $\Phi_2(2)=3$, is $2^a+1$. Thus every
$B_d$ is prime to three, and the ordinary squarefreeness of this source
makes the different blocks pairwise coprime. Each $B_d>1$: in the complex
root product each $|2-\zeta|>1$ for a primitive $2d$th root $\zeta\ne1$,
and the positive value equals the product of these absolute values.

Since $d$ is odd, Möbius inversion gives
$$
\Phi_{2d}(2)=\prod_{e\mid d}(2^e+1)^{\mu(d/e)}.
$$
All factors here are odd and so invertible modulo eight. Every $e>1$
dividing $d$ is at least five; its factor is one modulo eight. The $e=1$
term gives $3^{\mu(d)}\equiv3\pmod8$, since $d$ is squarefree and
3 is self-inverse modulo eight.

If $B_d$ contains a negative prime, it supplies a paying binary root directly.
Otherwise all its primes are one modulo three and are 1 or 3 modulo eight.
At least one is 3 modulo eight, because $B_d\equiv3\pmod8$. This yields
a binary prime $r\equiv19\pmod{24}$, and $(r+1)/4\equiv2\pmod3$ has a
negative prime factor supplying the payment indirectly. Different blocks
have disjoint source primes, and the uniqueness of ordinary suppliers,
including separation from the binary source, makes all chosen payers distinct.

No direct payer is 5, since the binary exponent is odd. An indirect 5 would
have to be supplied by 19, already its unique supplier. But 19 is not a
binary source: the order of $-2$ modulo 19 is 9, while $3\nmid a$. Hence
all the blocks use the six available slots besides 5. This proves
$$
2^{\omega(a)}-1\le6,\qquad\omega(a)\le2.
$$

For each divisor $e>1$ of odd $k$, the base-two primitive-divisor theorem
gives a prime dividing $2^e-1$ whose order for 2 is $e$; the sole exception
at $e>1$ is 6. These primes are distinct and all divide $2^k-1=a$.
Consequently $\tau(k)-1\le\omega(a)\le2$. Thus $k$ is a prime or a prime
square. Together with the even-index theorem this is the remaining potentially
unbounded family. It proves no uniform bound within these two shapes.
[Bart Michels, Zsigmondy's theorem and proof](https://pommetatin.be/files/zsigmondy_en.pdf)
