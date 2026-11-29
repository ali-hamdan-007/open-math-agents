# An asymptotic size restriction from an integer remainder

Let x < y < z be the prime roots of the doubled moment cubic F, where

```
h = p² + p + 1
F(u) = 2u³ − [h(q+1) + 2p³]u²
           + [2p⁴ + 2p³q + h(q+1) − 2]u − 2p⁴q − 24.
```

In the remaining odd orientation the known root bounds give q < x < p.
The parameter congruences are recorded in [the earlier local analysis](a056777_local_obstructions.md).
Along any sequence of candidates with p tending to infinity,

```
liminf q⁴/p³ ≥ 52.
```

Every finite accumulation point is a positive integer K satisfying
K = 4 (mod 16), K = 0 or 1 (mod 3), K = 2 or 3 (mod 5),
and K ≠ 6 (mod 7).

Restrict to a sequence with q = O(p^(3/4)). Vieta's formulas give
e₁ ∼ p³, e₂ ∼ p⁴ and e₃ ∼ p⁴q for the elementary symmetric functions.
Since z ≥ e₁/3 and x+y ≤ e₂/z, we obtain x+y = O(p) and z ∼ p³.
It follows that xy = e₃/z ∼ pq = o(p²) and x+y = (e₂−xy)/z ∼ p,
so x = o(p) and y ∼ p.

Put d = x−q and A = p²+p−1. Direct evaluation gives

```
2d(y−q)(z−q) = −F(q) = A(q³−q) + 24.
```

Since (y−q)(z−q) ∼ p⁴, it follows that d = O(q³/p²) = O(p^(1/4))
and d = q³/(2p²) + o(p^(1/4)). Also d ≥ 2 because both x and q are odd.

Reducing F(q+d) modulo A gives the integer remainder

```
R = −(4d²+6d)p − 4dpq + 2dq² + 4d²q + 2d³ + 4d − 24.
```

The identity follows by substituting p² = 1−p, p³ = 2p−1 and
p⁴ = 2−3p modulo A. In particular A divides R. After division by dpq,
the positive terms in R are O(q/p + d/p + d²/(pq) + 1/(pq)) = o(1).
Therefore R < 0 eventually. Every term except −4dpq is o(p²), so

```
K = −R/(2A) = 2dq/p + o(1) = q⁴/p³ + o(1).
```

This is a positive integer since R is even and A is odd.
In fact R = 8 (mod 16). To see this, write d = 2e.
The assumptions p = 3 (mod 4), q = 3 (mod 8) give q² = 9 (mod 16).
The displayed remainder becomes −12ep + 4e − 8 = 8 (mod 16).
As A is odd this implies K = 4 (mod 8).

The companion script strengthens the congruence by checking the three
Vieta identities and R+2AK = 0 modulo 32. It enumerates p and q modulo
64 because the monic cubic coefficients are halves of the coefficients
of F. Among unit triples and p and q satisfying the given side
conditions it finds K = 4 (mod 16). The same check modulo 3, 7 and 25
gives K = 0 or 1 (mod 3), K ≠ 6 (mod 7) and K = 2 or 3 (mod 5).
The unit requirement holds eventually at every checked modulus: the
estimate for d and d ≥ 2 give q³ at least a positive constant times p²,
and all roots exceed q.

On any subsequence along which q⁴/p³ has a finite limit, the positive
integers K converge to that limit, which must satisfy the congruences.
The first three positive values allowed modulo 16 are 4, 20 and 36.
Each fails modulo 5. The next value, 52, satisfies all four conditions.
