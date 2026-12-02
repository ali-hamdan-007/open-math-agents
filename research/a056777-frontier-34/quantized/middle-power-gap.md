# A uniform lower bound on q¹¹/p⁹

Along any sequence of remaining-orientation candidates with p→∞, each finite accumulation point T of q¹¹/p⁹ has N=9T/128 a positive integer satisfying

    N≡3 (mod 4),        N mod 9 ∈ {0,2,5,8}.

In particular liminf q¹¹/p⁹ ≥ 1408/9. This is a necessary condition for candidates.

Take any subsequence on which q¹¹/p⁹→T is finite. Then q=o(p). Use the notation of middle-gap.md and its cited root-size estimates. In particular K∼q⁴/p³→∞, u∼2q/p and (Ku)³/K∼8q¹¹/p⁹ remains bounded. Thus u=O(K⁻²⁄³). Put m=−M and h=m/K. The exact integer M and its analytically verified Taylor expansion yield

    h=3u/16+9u²/64+29u³/256+49u⁴/512
        +O(vu⁴+u⁵+K u⁶).

Indeed one divides −W by vu⁴, uses its coefficients through u⁹ (all divisible by v), and bounds its analytic tail of order u¹⁰ uniformly. The error is o(u⁴) because v=1/K→0 and Ku²=O(K⁻¹⁄³). In particular m>0 eventually, m∼3Ku/16 and 4 divides m, by its definition and the evenness of d.

Inverting the series, or expanding the right side below in powers of u, gives

    1/u=3/(16h)+3/4+2h/9−4h²/27+o(h²).

Multiplying by K yields

    d=3K²/(16m)+3K/4+2m/9−4m²/(27K)+o(m²/K).

The signed error here is smaller than the final nonzero term even when T=0. Since K≡4 mod 8, the integer

    N=27(K/4)²+27Km/4+2m²−9md

satisfies N≡3 mod 4. Reduction modulo 9 gives N≡2m² mod 9. The expansion shows N∼4m³/(3K)∼9q¹¹/(128p⁹). Thus the integers N converge to 9T/128, are eventually positive, and stabilize at the limit. The first positive integers congruent to 3 mod 4 are 3,7,11. Of these only 11 is an allowed residue modulo 9. This proves the claim.
