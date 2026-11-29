# At least five repeated odd primes in the saturated odd-exponent branch

Model `gpt-6.2-astra`. The exact target is H1 in `reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R2.H1.R1.lean`, upstream commit `3ae538b4488f9b94ee8d5479a52b7d3f8826c561`. For every n satisfying its hypotheses, the repeated odd support S has at least five elements. This is a partial result for the requested uniform bound on the dyadic exponent a. No bound on a for larger supports is established. This is an exact-arithmetic proof with a Python finite certificate, not a machine-checked Lean theorem.

## Unitary balance and saturation

Put e_p=v_p(n), a=e_2, R=S without 3, and k=|R|. Positivity follows from the target's hypotheses. Unitary perfection gives the integer identity product_(p|n)(p^{e_p}+1)=2n. At every odd prime q, the sum of the incoming q-valuations of the components is exactly e_q. In particular all odd prime divisors of components lie in n, and a simple q occurs in exactly one component, exactly once. At 3, the components 2^a+1 and 5+1 each contribute exactly one. At 5, the component 3²+1 contributes one. These budgets forbid any other incoming 3 or 5. Moreover 3∤a, since an odd multiple of 3 makes 2^a≡8 mod 9.

Let P be the simple primes other than 5 (all >5). Each p in P satisfies p≡1 mod 3 and p≢4 mod 5. Each r in R satisfies r≥7 and e_r≥m_r, where m_r is the first i≥2 with r^i≢2 mod 3 and r^i≢4 mod 5. Taking the 2-adic valuation of the integer identity shows that a+1 is at least k+9, from the k+1 repeated odds and at least eight simple odds. In particular a is at least the least odd integer ≥k+8 coprime to 3. The exact abundance formula after removing factors at 3 and 5 is

    log(3/2) = log(1+2^(-a)) + sum_(r in R) log(1+r^(-e_r)) + sum_(p in P) log(1+1/p).

Here (1+1/9)(1+1/5)=4/3. We majorize the dyadic term by 2^(-a) and bound a logarithm at argument x=1/q by x−x²/2+x³/3. The alternating series, or integration of 1/(1+x)≤1−x+x², proves this upper bound.

## Chains and root bounds

For each p in P with a divisor q in P of p+1, choose one such q and direct an edge p to q. Every q has at most one parent by its exact incoming budget e_q=1. The finite graph is a disjoint union of descending paths since q≤(p+1)/2<p. At its smallest node (a root) q+1=2^j u with j≥1 and every prime of u in R. Indeed 3 and 5 are saturated and every other odd divisor is in n. A root may have u=1. This orientation makes it possible to bound all paths separately. Allowing distinct paths to use the same candidate prime in their respective upper envelopes only increases the bound.

A path growing from q has next node p=mq−1 with m even and m≡2 mod 3, so m=2,8,14,… . Since p−1≥2(q−1), the full logarithmic mass above and including q is at most the geometric sum 2/(q−1). For q≤10^6 the script uses its cubic logarithm upper bound plus the largest tail over admissible next primes p≤10^6. At the first unexamined candidate p0 the entire remaining tail is bounded by 2/(p0−1), including when the loop exits early because that amount is ≤ an existing bound. Each recursive invocation has strictly larger argument. Below the cutoff the sieve uses only primality and the necessary residue constraints at 3 and 5. This intentionally permits additional candidates.

For a fixed odd smooth u, the possible j have a fixed parity since q≡1 mod 3. The program sums all possible root envelopes through the cutoff. If j0 is the first exponent beyond it, the omitted contributions total at most 8/[3(2^j0 u−2)]. This follows by starting at 2/(2^j0 u−2) and using ratio at most 1/4. This also bounds the tail of the pure dyadic roots (u=1). If a fixed repeated prime r is itself a pure dyadic root candidate (r+1 a power of 2), its exact corresponding upper summand is omitted since it cannot be simple.

For nonempty support T⊆R let M=product_(r in T) r. Each u with precisely this support has u≥M. Summing the chain bound over its parity of j gives an upper bound (4/3)M/[(M−1)u], using 2/(2^j u−2)≤[M/(M−1)]2^(1−j)/u. The sum of 1/u over all such u is product_(r in T)1/(r−1). For explicit primes the script enumerates all such u≤10,000 and replaces their geometric bound by the sharper fixed-u certificate above. If all u>10,000 it uses the whole geometric expression. The generic bound is valid without any finite cutoff.

## Infinite prime coverage and integer rounding

There are 38 primes in [7,180]. A profile records the subset of these actually repeated, followed by one symbol for each of the remaining repeated primes, each ≥181. These primes are treated as separate labelled variables, including when their lower endpoints agree. Every nonempty subset of the repeated slots is charged exactly once. Subsets containing a symbol use only the preceding monotone geometric expression with every such prime replaced by 181. Its factors M/(M−1) and 1/(r−1) are all decreasing. For a repeated wildcard, m=2 is sufficient. A k-slot profile therefore covers actual lists with arbitrary distinct large primes. The number of profiles is sum_(i=0..k) C(38,i), yielding respectively 39, 742, and 9,178.

All upper endpoints for logarithmic masses are rounded upward in units 10^(-12). The pure-root subtraction deletes an identical upward-rounded contribution that was actually included in the sum. The unreplaced mass of omitted u is evaluated with exact rational arithmetic. The comparison lower bound for log(3/2) is 2/5 + 2/(3·5³) + 2/(5·5⁵), by the positive series 2 atanh(1/5). It exceeds 0.405461333. The largest certified upper bounds for k=1,2,3 are respectively 0.332335986182 for (19), 0.373144406022 for (11,19) and 0.404173109762 for (11,17,19). Every profile therefore contradicts the exact identity. Since the target requires |S|≥2, the remaining supports satisfy |S|≥5. The target's optional residue table for 7 is unnecessary for this conclusion.

To reproduce the exhaustive comparisons run `python3 support_certificate.py 1 2 3` from this directory and compare its stdout with `base_output.txt`.
