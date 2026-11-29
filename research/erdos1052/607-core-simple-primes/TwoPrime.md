# Two repeated primes in the simultaneous 223 and 607 branch

Let a = v₂(n) = 2^t u, u odd, in the exact H3 target named in Proof.md. Assume the repeated support has size two. One member r divides F = 2^(2^t)+1 and is 2 modulo 3. The other member p satisfies p ≤ 31969, while r ≥ 114689. In what follows, simple means valuation one in n.

1. If 3967 is not simple, then 8191 is simple and p belongs to the following set of 16 primes. Every one is 1 modulo 3 and fails the congruence 1 modulo 512.

       2707 2719 2791 2851 3019 3061 3109 3181
       3331 3391 3709 3769 4159 4231 4261 4951

2. In this branch 16 divides v_p(n), gcd(a,2^a+1) = 1, and every noninitial odd cyclotomic layer of the dyadic seed is squarefree and has only primes 1 modulo 3. The layers are pairwise coprime.
3. At any dyadic level, if p > 7411, then 3967 is simple and exactly one of 7933 and 8191 is simple. If p > 24391, at least one of 16381 and 19423 is also simple.

These facts do not bound a. The present proof supplies no upper bound even on prime values of u in the no-3967, rank-two branch. Existence of actual candidates remains open.

## All-layer mask computation

Run `python all_two.py` and `python component.py` beside `core.py`, `verify.py` and `component_data.json`. All calculations use the Python standard library. The first output is in `all_two_results.txt`. The second checks the union of the allowed prices and all 64 exponent obstructions. The directory's generic-cutoff experiments are separate from these results.

The Fermat anchor and finite simple-prime masks are proved in Proof.md. The thick product (1+5/r)(1+5/p) > 5001/5000 implies p ≤ 31969 using r ≥ 114689. For each mask, enumerate all primes p in the interval from the packing minimum to this cutoff. Remove options inconsistent with forced repeated children. Bound the other simple contributions exactly as in Proof.md, charging the singleton p by its own sieve weight. For the singleton r take the maximum of the three possible finite weights through 4,000,000 and C/(2 × 4,000,000). Put H = 114689. The remaining higher powers and mixed smooth starts have total contribution at most

    C [p/(p-1) × H/(H-1) − 1 − 1/p − 1/H].

Indeed the expression after C is a sum of nonnegative reciprocal monomials p^(-i) H^(-j) with i+j ≥ 2, termwise dominated in the correct direction when H replaces r. The repeated vertex contributions are at most p^(-2)+H^(-2). All quantities are rational. If the full upper estimate for unpaid weight falls below 1−V/2, where V is the paid abundance, the pair is impossible. The output records each surviving mask on the eight optional simple primes and its extremal surviving p. Its nine masks omitting 3967 together have exactly the 16 possible p above; every surviving mask omitting either the required partition at p>7411 or the additional pair at p>24391 has its largest p at most the respective threshold.

The seven fixed odd components together with 3967 and 8191 have abundance exactly 8796093022208/4398379319617, leaving normalized gap 332808513/4398379319617. Paying 7933 as well makes the gap negative. Paying both 16381 and 19423 also makes it negative. Thus 3967 and 8191 can coexist in the abundance relaxation, but neither of these further payments can coexist with that pair.

## Repeated exponent and seed arithmetic without 3967

For each of the 16 possible p, and each h = 0,1,2,3, the data give a chain of primes q₀,…,qₖ. The first divides p^(2^h)+1. Every subsequent qᵢ divides qᵢ₋₁+1. Every nonterminal prime of the chain differs from p and is ineligible to be r because it is too small or fails one of the anchor congruences. If v₂(v_p(n)) = h the initial prime divides p^v_p(n)+1, and all nonterminal primes must be simple. The terminal prime is either absent by the small support hypothesis or its simple valuation has already been exhausted by a distinct component. This contradiction for all four h proves the divisibility by 16. The verifier checks primality by trial division for small factors and Lucas certificates for the larger factors. It also checks the source distinction for every occupied terminal.

For every odd divisor d of u, write G(d) = 2^(2^t d)+1. Then F = G(1) divides G(d), which divides 2^a+1. Every seed prime q dividing G(d) has a base-2 order whose valuation at 2 is t+1. Since t ≥ 7 and 2 is a quadratic residue modulo q, it follows that q is 1 modulo 2^(t+2), hence 1 modulo 512. The listed p therefore never divides any G(d). The prime 5 does not divide G(d) by the same order test. No other simple prime can be 2 modulo 3: its successor would spend the 3 valuation already taken by 5+1. Thus r is the sole possible prime 2 modulo 3 in G(d). Its valuation in F is odd, since F is 2 modulo 3.

If r divided u, the divisor G(r) would have v_r(G(r)) = v_r(F)+1 by odd-prime LTE. This even valuation contradicts G(r) being 2 modulo 3. Therefore r does not divide u. If an odd q divided both u and G(u), then q divides G(u/q), by Fermat's congruence X^q ≡ X modulo q. Another LTE application gives v_q(G(u)) ≥ 2. Such a prime must be repeated in n, but q cannot be p, and r does not divide u. This proves gcd(a,G(u)) = 1.

With X = 2^(2^t), factor G(u) as the product of Φ_(2d)(X) over d dividing u. The initial factor for d=1 is F. Every odd prime of G(u) other than r is simple in n and so occurs only once in G(u). Since r does not divide u, LTE gives v_r(G(u)) = v_r(F). Thus no factor with d>1 contains r; each is squarefree, and all its primes are 1 modulo 3. Each of their primes occurs exactly once across all the factors. In particular the noninitial layers are pairwise coprime and coprime to F. Equivalently in the base 2 these are the factors Φ_(2^(t+1)d)(2). This leaves the problem of bounding odd u whose noninitial layers meet these conditions, as well as the other simple-prime and cardinality branches.
