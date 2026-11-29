# Simple-prime chains force at least eighteen repeated odd primes

In the exact live branch `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R2.H3`, let $S$ be the set of **all** repeated odd prime divisors of $n$. This cardinality includes both $5$ and the chosen repeated prime $z\ge257$. The revised chain bound rules out $|S|=14,15,16,17$. Together with the established exclusion through 13, this gives $|S|\ge18$.

## Bounding a region

Fix $m=|S|$ and put $U=S\setminus\{5,z\}$. A region fixes the initial segment $F$ of the ordered elements of $U$. All remaining $r=m-2-|F|$ entries are at least the prime $b$, which exceeds every entry of $F$. Let $B=\{5\}\cup F$ and use the mod-3 character $\chi$. Write

$$M=\prod_{p\in B}\frac p{p-1},\quad J=\prod_{p\in B}\frac p{p-\chi(p)},\quad T=\frac{M+J/3}{2}.$$

Every simple odd prime is at least 13 and $1\pmod3$. Its simple parent, if present, is unique by the exact balance and has form $(6j+2)p-1$ with $j\ge0$. Choose a simple child for each simple prime whose successor $p+1$ contains one. This partitions the simple prime set into chains starting at leaves. A chain starting at $p$ has total reciprocal weight bounded by $1/p+1/(p-1)$ because $p_{i+1}-1\ge 2(p_i-1)$. A leaf denominator $d=p+1$ is even, is $2\pmod3$, and has all odd factors in $S$.

Let $d=xh$ separate the factors supported on $\{2\}\cup B$ from those on $\{z\}\cup(U\setminus F)$. For $h=1$, the reciprocal mass of all candidate denominators is exactly $T$. For fixed $h>1$, it is at most $T/h$. In fact the unsigned and signed reciprocals of the allowed $x$ before filtering modulo 3 sum to $M$ and $-J/3$. Choosing $x\equiv 2h^{-1}\pmod3$ gives the mass $(M+\chi(h)J/3)/2\le T$.

For $h=1$, compute an upper chain weight $W_F$ by starting with $C_0T$ for $C_0=(25/12)(14/13)$. This coefficient is valid since $p\ge13$ and $(p+1)(1/p+1/(p-1))\le C_0$. Enumerate all $\{2\}\cup B$-smooth positive $d\le100000$ and replace the default $C_0/d$ when $d\equiv2\pmod6$. If $p=d-1$ is below 13, composite, or in $B$, replace by zero. Otherwise replace by the smaller of the default bound and the bound from testing the least possible parent, using tail weight at most $2/(s-1)$ for a parent $s$. Test multipliers $2,8,\ldots,140$ for primality and use the lower bound $146p-1$ if they all fail. At $p=31$, the tail is at most $\max(2/246,1/61+2/486)$ because $2\cdot61-1=121$ is composite. At $p=19$, use $\max(2/150,1/37+\max(2/294,1/73+2/582))$ because $2\cdot73-1=145$ is composite. These are the previously audited chain bounds.

Let $L$ be the first $r$ primes at or above $b$. All unknown primes of $U$ are bounded from below coordinatewise by $L$. For $r>0$ set $d_0=2\min(257,b)$ and for $r=0$ set $d_0=514$. Every $d$ with $h>1$ is at least $d_0$. Hence the chain reciprocal mass at each such denominator is at most $C/d$, where $C=d_0/(d_0-1)+d_0/(d_0-2)$. This follows from monotonicity of $d/(d-1)+d/(d-2)$. Since every outside $h$ is supported on the $r$ unknown primes and $z$, define

$$D=\frac{257}{256}\prod_{p\in L}\frac p{p-1},\qquad W=W_F+C T(D-1).$$

Coordinatewise monotonicity gives $\sum_{h>1}1/h\le D-1$. Allowing $L$ to contain any coincident comparison value, including 257, only enlarges the Euler-product estimate. The whole simple-prime product is at most $e^W$. The remaining factors contribute at most

$$K=(1+2^{-16})(1+257^{-2})\prod_{p\in B}(1+p^{-2})\prod_{p\in L}(1+p^{-2}),$$

since $a\ge16$ and the repeated odd primes all have exponent at least two. For $0\le W<1$ the exact test uses $K E(W)$ where

$$E(x)=\sum_{i=0}^4 x^i/i! + x^5/[120(1-x/6)].$$

This upper-bounds the exponential by geometric comparison of the remaining Taylor terms. When $K E(W)<2$, every assignment in that region contradicts unitary perfection.

## Exhaustiveness

Start at $F=\varnothing,b=7,r=m-2$. If the region does not close and $r>0$, split the region according as its smallest unassigned prime equals $b$ or is larger. In the first child append $b$ to $F$, decrease $r$ by one, and replace $b$ by its successor prime. In the second child advance $b$ to the same successor and retain $F,r$. These alternatives cover the region. The second child includes all arbitrarily large possibilities for that entry. A region with $r=0$ is a fixed tuple for $U$, with $z$ still variable. The search either closes such a region or explicitly prints a barrier and stops. Finite completion with every terminal region closed therefore certifies the entire size. The list of consecutive primes below 10000 is an implementation resource. The program throws if it would run out, so no bound on the unknown primes is assumed. The final tail region always extends through infinity.

## Directed integer arithmetic

The C++ checker represents a value by its numerator over $2^{44}$. Products and divisions of positive upper bounds are rounded up where their operands have the monotonicity used in the displayed formulas. The helper `up(n,d)` takes a ceiling for an exact rational. `mul(a,b)` takes the ceiling of a product of two upper bounds. `per(a,b)` divides an upper bound by a positive exact integer with ceiling. The exponential tail's denominator $1-W/6$ is rounded **down**, by subtracting the rounded-up estimate of $W/6$ from one. Its final division uses the rounded-up numerator and that positive lower bound. The sum and the core factors are nonnegative. A weight outside $[0,1)$ prevents the region from closing.

For a denominator $d$, let $g=C_0/d$ and let $v$ be its verified chain allowance. A completely excluded denominator uses discount $\lfloor2^{44} g\rfloor/2^{44}$. A possible leaf uses discount $\max(0,\lfloor2^{44}g\rfloor-\lceil2^{44}v\rceil)/2^{44}$ or a smaller value when a sum of ceilings bounds $v$. Those lower bounds on the discounts are subtracted from an upper bound on $C_0T$. Incrementally adding a prime $p$ appends precisely the smooth denominators $d p^j\le100000$ with $d$ in the old list and $j\ge1$. No newly appended eligible denominator has $d p^j-1$ in the old fixed prefix, as it is an even multiple of $p$ and the older primes are smaller. If $p+1$ is in the old list, replace its stored partial discount by its full discount exactly once. Each stored discount is thereby appropriate for its final fixed set. All scale multiplications use signed 128-bit intermediates. The sieve tests primality up to $146\cdot100000$ and the checks use only that range. An overflow-sanitized reproducibility command is provided below.

The size-eighteen survivors are excluded by [the exact 5-adic argument](h3-card-eighteen-five-balance.md).

## Reproduction

The C++ run gives these upper bounds, rounded upward to 12 decimals.

| $|S|$ | Closed regions | Maximum upper bound |
| ---: | ---: | ---: |
| 14 | 9,371 | 1.999999121231 |
| 15 | 28,336 | 1.999998896722 |
| 16 | 89,344 | 1.999999593797 |
| 17 | 301,122 | 1.999999998327 |

At size 18 the first fixed tuple left unresolved is

$$U=(7,11,17,23,29,37,41,47,53,59,61,71,83,89,101,103).$$

Here the unrounded rational estimator is strictly between $2.003037328955$ and $2.003037328956$. This is a barrier of this estimate, with $5,z$ in addition to the sixteen displayed primes. The fixed tuple previously obstructing size 14 now has upper estimate $1.948622323141$.

Commands from the `sieve` directory next to this note:

```sh
g++ -std=c++17 -O2 -fsanitize=undefined -fno-sanitize-recover=all verify-h3-card-tail.cpp -o /tmp/h3-card-tail
for m in 14 15 16 17; do /tmp/h3-card-tail "$m"; done
/tmp/h3-card-tail 18 --first
python verify-h3-card-tail-exact.py
python verify-h3-card-tail.py 14 15 16 17 18
```

The size-18 C++ invocation exits with code 1 by design after printing the barrier. `verify-h3-card-tail-exact.py` uses standard-library fractions to reconstruct every tightest region and the two specified fixed examples without directed rounding of discounts. `verify-h3-card-tail.py` independently partitions the entire search in Python, using exact `Fraction` operations for all products and the exponential test, and rounding each nonnegative discount down to a multiple of $2^{-60}$. The two Python scripts import the audited `verify-h3-weighted-quarter-mass.py`. This bound concerns repeated-support cardinality. The uniform upper bound on $a$ remains open.
