# An odd integer restricts q⁹/p⁷

Suppose the smaller odd endpoint is p⁴q and the larger endpoint is a product of three distinct primes, as in the [moment reduction](../asymptotic-gap.md). As p tends to infinity through candidates, every finite accumulation point T of q⁹/p⁷ satisfies

    3T/8−T²/512 ∈ 21 + 24ℤ.

In particular the lower limit is at least 96+16√42. This excludes q of order p^(3/4) altogether. It leaves open whether any sequence of candidates exists.

Take a sequence on which q⁹/p⁷→T<∞, so q=o(p). All root-size estimates and implicit expansions of uniform-gap.md apply under this hypothesis alone. In particular K→∞, u=K/d→0, v=1/K→0, and the integer L of that note satisfies L∼q¹³/(256p¹⁰). Thus L>0 eventually and r=L/K→T/256.

The normalized analytic root J has additional terms

    −(1−22v)u⁵/32 − (7−160v+184v²)u⁶/256 + O(u⁷)

after its degree-four expansion. The accompanying script verifies these coefficients by substitution. Analyticity near (u,v)=(0,0) gives a uniform remainder. Define

    a=1−24/K, b=1−22/K, c=(7−160/K+184/K²)/8,
    D=K⁴/(512L), s=K/D, w=d/D.

The defining identity for L and the J expansion yield

    w=a+b(s/w)+c(s/w)²+O((s/w)³).

Here w→1, and s=512L/K³=O(K⁻²). Expanding the right hand side first to constant order, then to first and second order (with a bounded away from zero), gives

    w=a+(b/a)s+(c/a²−b²/a³)s²+O(s³).

Since b/a=1+2/K+48/K²+O(K⁻³) and c/a²−b²/a³=−1/8+O(1/K),

    d=Da+K+2+48/K−64L/K²+O(K⁻²).

The error uses L=O(K), D s³=K³/D²=O(K⁻³). The odd integer

    N=2L(d−K−2)−(K⁴−24K³)/256

therefore converges to 96(T/256)−128(T/256)². To see oddness, K≡4 mod 8 makes (K/4)³(K/4−6) odd. A convergent sequence of odd integers has an odd integer limit.

To strengthen the oddness condition, set k=K/4. The earlier mod-32 moment calculation gives k≡1 modulo 4. The defining formula for L gives L≡d/2 modulo 2. Hence L(d/2−K/2−1) is even, so 2L(d−K−2) is divisible by 8. Both k=1 and k=5 modulo 8 give k³(k−6)≡3 modulo 8. Thus N≡5 modulo 8.

For the modulo-three test, p and q occupy opposite nonzero residue classes. Substituting all unit roots x,y,z into the three Vieta identities, then evaluating R+2AK and the formula for L, leaves just the following rows, in the order (p,q,x,d,K,L):

    (1,2,1,2,1,1), (1,2,2,0,0,0), (2,1,1,0,0,0).

Each gives N≡0 modulo 3. Combining with the modulo-eight result gives N≡21 modulo 24. The quadratic 3T/8−T²/512 has maximum 18, so it can take an allowed value only at −3 or below. For nonnegative T, solving that inequality gives T≥96+16√42. This is an asymptotic necessary condition. It gives neither an explicit cutoff for p nor existence at the first permitted limiting ratio.
