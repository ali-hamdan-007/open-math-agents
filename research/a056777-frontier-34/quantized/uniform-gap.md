# A second integer gap

For candidates in the remaining odd orientation with p tending to infinity, every finite accumulation point of q¹³/p¹⁰ is a positive multiple of 256. In particular its lower limit is at least 256.

We work under q=o(p), a condition which in particular holds on any subsequence on which q¹³/p¹⁰ stays bounded. For definitions of F, R and A, see the [first gap argument](../asymptotic-gap.md). Write x=q+d for the least root. The estimates in the first gap proof use only q=o(p) to obtain z∼p³ and y∼p. Indeed z≥e₁/3, x+y≤e₂/z=O(p), z∼p³, xy∼pq and x+y∼p. Their product and sum give x=o(p) and y∼p. The evaluation 2d(y−q)(z−q)=A(q³−q)+24 first gives q→∞ since d≥2, and then d∼q³/(2p²). Consequently d/q→0. In R the term −4dpq dominates, since d/q→0, q/p→0 and q→∞. Thus K=−R/(2A)∼2dq/p∼q⁴/p³. It is a positive integer eventually and the elementary congruence R≡8 mod 16 in the first gap proof gives K≡4 mod 8. In particular 24 is excluded.

Use u=K/d and v=1/K. Set H=K³p/d⁴ and J=K²q/d³. Then u∼2q/p→0 and (H,J)→(16,8). In the polynomial equations F(q+d)=0 and R+2AK=0, substitute p=H/(u⁴v), q=J/(u³v), d=1/(uv), K=1/v. Multiply the equations by u¹⁷v⁵ and u⁸v³ respectively. Both resulting expressions are polynomials in u,v,H,J. At u=0 they are H²(2H²−J³) and 2H(H−2J). The Jacobian in H,J at (16,8) has determinant 524288. At each accumulation point v₀ of v, the analytic implicit function theorem therefore supplies the unique local branch near (u,v,H,J)=(0,v₀,16,8). Its expansion is

    H=16−20u+6u²−(1−36v)u³/4−(1+4v)u⁴/16+O(u⁵)
    J=8−8u+u²/2+3vu³−(1−24v)u⁴/32+O(u⁵).

The remainders are uniform for v in a sufficiently small closed neighborhood of v₀ by analyticity. Substitution of the two degree-four polynomials into both equations gives zero through order four, verifying the coefficients by uniqueness. See verify_uniform.py for exact algebra.

Define the integer

    L=(8d³−8Kd²+K²(d/2+3−q))/16.

Indeed d is even and 4 divides K. The expansion for J gives

    L=K⁴/(512d) · [1−24/K+O(K/d)].

If K stays bounded on an infinite subsequence, pass to a constant value. Then d→∞ because u→0, and 1−24/K is nonzero. The resulting integer L tends to zero while remaining nonzero, a contradiction. Thus K→∞ and L∼K⁴/(512d)∼q¹³/(256p¹⁰). Along any subsequence with finite limit of q¹³/p¹⁰, these eventually positive integers converge and hence stabilize, proving the assertion.
