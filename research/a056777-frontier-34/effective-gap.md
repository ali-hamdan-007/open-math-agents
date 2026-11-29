# An effective exclusion from the integer remainder

For every candidate in the remaining odd orientation with p ≥ 4 × 10⁹,
one has q⁴ > 40p³. Use the notation and integer remainder from the
[asymptotic gap proof](asymptotic-gap.md). Suppose q⁴ ≤ 40p³, so that
q/p ≤ 1/100. Write e₁, e₂, e₃ for the elementary symmetric functions
of the roots x < y < z. Since p and q are at least 3, the moment cubic
gives

```
p³ ≤ e₁ ≤ p³(1 + q/p)
p⁴ ≤ e₂ ≤ 1.02p⁴
e₃ = p⁴q + 12.
```

The first upper bound uses (p²+p+1)(q+1)/2 ≤ p²q.
Since z ≥ e₁/3, we get x+y ≤ e₂/z ≤ 4p and hence
z = e₁−x−y ≥ 0.99p³. It follows that xy = e₃/z ≤ 2pq. Therefore

```
x+y = (e₂−xy)/z ≥ (p⁴−2pq)/(1.01p³) ≥ 0.98p.
```

Thus y ≥ 0.49p, whence x ≤ 2pq/(0.49p) < 5q. In particular
y−q ≥ 0.98p−6q ≥ 0.92p and z−q ≥ 0.98p³. Using A = p²+p−1
and d = x−q, the evaluation at q yields

```
2d(y−q)(z−q) = A(q³−q) + 24 ≤ 1.02p²q³,
d ≤ 0.6q³/p².
```

Since d ≥ 2, we have q > 25. All primes in the modular calculation of
the asymptotic gap proof other than the small moduli themselves are
therefore unit residues at those moduli, so its residue restrictions
apply here.

The positive terms of R divided by 4dpq have sum
q/(2p) + d/p + d²/(2pq) + 1/(pq). As d/q ≤ 0.6(q/p)², this
sum is less than 0.01. Thus R < 0, and A ≥ p² gives

```
0 < K = −R/(2A)
      ≤ 2dq/p + 2d²/p + 3d/p + 12/p²
      ≤ 1.2(q⁴/p³) + 0.72(q⁴/p³)(q/p)² + 1.8(q/p)³ + 12/p²
      < 49.
```

The modular restrictions require K ≥ 52, a contradiction.
