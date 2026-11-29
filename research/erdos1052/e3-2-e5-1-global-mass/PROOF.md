# All support sizes require reciprocal mass above 1/12

Model `gpt-6.2-astra`. For every number satisfying H1 in `reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R2.H1.R1.lean` (upstream commit `3ae538b4488f9b94ee8d5479a52b7d3f8826c561`), let R be its repeated odd primes other than 3. Then

    T = sum_(r in R) 1/(r−1) > 1/12.

Consequently min R < 12|R|+1, or equivalently min R ≤12|R|−1 since its elements are odd. The proof is independent of the finite-cardinality verification. It does not provide an upper bound for a.

Write e_p=v_p(n), a=e_2. The identity 2n=product_(p|n)(p^e_p+1) makes the incoming valuation at an odd prime q exactly e_q. The components 2^a+1 and 5+1 consume the two units at 3; the component 3²+1 uses the unit at 5. The at least eight simple primes and the repeated odd primes (at least two) each contribute at least one unit at 2. Thus a+1≥10, and a≥11 since a is odd and 9∤2^a+1 excludes a=9. After removing the components at 3 and 5 from the abundance formula, one has

    log(3/2)=log(1+2^(−a)) + sum_(r in R)log(1+r^(−e_r)) + sum_(p ordinary simple)log(1+1/p).

Every ordinary simple p is 1 mod 3 and is not 4 mod 5. For each such p choose one ordinary simple divisor of p+1 if any. These choices form disjoint decreasing paths since the incoming budget at a simple prime is one and each odd divisor of p+1 is smaller than p. Their smallest nodes q satisfy q+1=2^j u with all prime factors of u in R. In the growing direction a next node p above q must have p=mq−1 with m=2,8,14,… . Since p−1≥2(q−1), the total path logarithm from a node q is at most 2/(q−1).

The pure roots u=1 have j odd, j≥3. The accompanying verifier bounds their total logarithmic mass by 277469/1000000. For each root ≤10^6, it evaluates the path envelope upward recursively over all prime eligible candidates up to the cutoff, with node weight x−x²/2+x³/3 for x=1/q (an upper bound on log(1+x)). Its first omitted successor p represents a total tail ≤2/(p−1). Since that bound decreases along the progression, subsequent candidates can be ignored once it falls below a previously evaluated branch. The contribution of all omitted roots is at most 8/[3(2^j−2)] starting at the first omitted odd j, as consecutive estimates shrink by a factor of at least four.

For non-pure roots let m=min R. For each fixed R-smooth u>1, possible j have fixed parity because 2^j u≡2 mod 3. A whole path contributes at most 2/(2^j u−2) ≤ (m/(m−1)) 2^(1−j)/u, since u≥m and j≥1. Summing over j, and then over all u>1, yields

    mass(non-pure roots) ≤ (4/3)(m/(m−1)) [product_(r in R)(1+1/(r−1))−1].

Assume T≤1/12. A repeated r=7 or 11 would exceed T by itself. If 13 is repeated, T≤1/12 requires R={13}. The last bound then gives 13/108, and the total logarithm is ≤277469/1000000+1/2048+1/169+13/108 < log(3/2), a contradiction.

In all other cases m≥17. For r≥19 the decreasing ratio (r−1)/r² is ≤18/361. For r=17, its exponent must be even by the budget at 3 and cannot be 2 mod 4 by the budget at 5. Hence 4|e17 and (17−1)/17⁴≤18/361. Thus the repeated logarithmic mass is at most (18/361)T. The product in the non-pure bound is at most exp(T); its prefactor is at most 17/12. For 0≤T≤1/12 the exponential series gives exp(T)≤1+T+T²/[2(1−T/3)], since successive terms after the quadratic have ratio at most T/3. The upper bound is monotone and hence may be evaluated at T=1/12. Adding the dyadic, repeated, pure and non-pure terms gives

    log(3/2) ≤ 294914838319/727776000000 < 19006/46875 < log(3/2).

The last strict lower bound is the sum of the first three positive terms of 2 atanh(1/5). The strict difference between the two fractions is 170189009/727776000000. This contradiction proves T>1/12.

Run `python3 verify_global.py` to reproduce `output.txt`. All comparisons use exact fractions. The finite primality and recursion checks are in Python, with no Lean certification claimed.
