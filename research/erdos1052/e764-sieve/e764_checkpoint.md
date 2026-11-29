# Factor-chain sieve for the exponent 764 branch

Target `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H2`.

**Result.** Every solution in this branch has **a ≥ 668**. If a = 4u with u odd, eight prime divisors of u are excluded by the stated residue list and a further 82 prime divisors through 1000 are excluded by explicit factor-chain collisions. The result uses the unitary-perfect equation, a ≡ 4 mod 8, and the residue list. The upper bound asked for in H2 remains open in this checkpoint.

## Exact balance and residue reduction

Put P = {p prime: p divides n, p ≠ 2,3}. Every prime in P occurs once in n. Thus unitary perfection gives

$$
(2^a+1)(3^{764}+1)\prod_{p\in P}(p+1)
=2^{a+1}3^{764}\prod_{p\in P}p.
$$

Every prime other than 2 and 3 appearing on the left is in P and has valuation exactly one. Consequently a prime q in P has exactly one supplier, namely one of the two seed factors or one component p+1. No supplier contains q². The edges p → q for primes q > 3 dividing p+1 are descending, because q ≤ (p+1)/2 < p. These edges give a forest, with the roots supplied by the two seed factors.

Write a = 4u with u odd. The excluded relation a mod (2d) = d holds exactly when a is an odd multiple of d, so it requires v₂(d) = 2. The eight d in the stated list with this valuation are 12, 20, 28, 52, 68, 76, 116 and 124. Dividing each by 4 gives the primes 3, 5, 7, 13, 17, 19, 29 and 31. For each one, say r, 4u is an odd multiple of 4r exactly when r divides u.

Here 41 divides 3^764+1 and 7 divides 41+1. Also 17 divides 2^a+1 since 2^4 ≡ −1 mod 17. The components at 3, 41, 7 and 17 together supply 1+1+3+1 = 6 units at 2. Hence a+1 ≥ 6 and u > 1. Any chain that forces 5 is subject to the same valuation-one rule.

## Checker and finite exclusion

For each odd prime p dividing u, the odd quotient u/p implies that 2^(4p)+1 divides 2^a+1. If q is a prime divisor of 2^(4p)+1, the order of 2 modulo q is either 8 or 8p. The order-8 prime is 17. In the second case q ≡ 1 mod 8, so 2 is a quadratic residue modulo q. Its order then divides (q−1)/2, giving q ≡ 1 mod 16p.

The verifier scans this progression through 20,000,000 and verifies the exact primes it finds by trial division. It factors each forced simple component q+1 by trial division, keeps the incoming supplier of each forced prime, and records a contradiction whenever a prime has two distinct suppliers or a supplier contains its square. It also checks membership and valuations of discovered primes in both seed factors. The recorded straight-line paths for 17 selected p use supplementary roots. The checker validates every prime along those paths by trial division or Pocklington, checks the input seed congruence independently, and checks each edge and terminal collision. It uses only the Python standard library. The Cunningham table is a discovery source for large 2-seed divisors. [Cunningham main tables, Table 2+(4k)](https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt).

The 82 extra exclusions and their witnesses are listed in `e764_sieve_output.txt`. Among them, p = 269 forces the prime 4326200033 into P, and 41 divides 4326200033+1. This conflicts with 41's supplier 3^764+1. Since 5 is in the residue exclusions and 269 is eliminated by this collision, the family u = 5^k·269^m cannot survive here. The least remaining prime divisor of u is 167, so 4u ≥ 668.

The checker also independently verifies 3^764+1 = 2·41·C with C odd and coprime to 41. The number C has **363** digits, is composite by a Fermat witness at base 2, and is not an integer perfect power by exact root searches. Hence C has at least two distinct prime divisors. The Cunningham table marks this residual component C363 and gives no factor of it. [Cunningham main tables, Table 3+, row 764](https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt).

## Why counting suppliers of 3 does not bound all roots

Every prime root q of 2^a+1 has order of 2 of 2-adic valuation 3. Thus q ≡ 1 mod 8 and, by quadratic reciprocity as above, q ≡ 1 mod 16. In particular v₂(q+1) = 1. Any such root for which q+1 has only prime factors 2 and 3 is therefore q = 2·3^j−1, with positive even j ≤ 764. The root 17 is one of these. This bounds the candidates for smooth roots that spend 3-adic valuation at the root itself.

The obvious stronger claim that each non-smooth root must spend some 3-adic valuation somewhere in its subtree fails at the level of the exact local forest rules. Let p = 41947 and q = 2013457. Both are prime, 41947 avoids all eight forbidden prime divisors of u, and ord_q(2) = 8·41947. Therefore q divides 2^(4u)+1 whenever u is an odd multiple of 41947. The checker verifies the subtree

| Prime r | Exact factorization of r+1 |
| ---: | :--- |
| 2013457 | 2·127·7927 |
| 127 | 2^7 |
| 7927 | 2^3·991 |
| 991 | 2^5·31 |
| 31 | 2^5 |

Its vertices are all one modulo 3. Its root is non-smooth and the subtree spends zero units at 3. Its leaves are the Mersenne primes 31 and 127, and its vertices are disjoint from {5, 7, 17, 41}. None of the displayed nonroot vertices is supplied directly by either seed at u = 41947. The factor chains from the other prime divisors of the seeds remain unresolved.

In any full forest a zero-3-cost subtree contains a Mersenne-prime leaf, and disjoint root subtrees cannot share such a leaf. Thus if the number of 2-seed roots itself were unbounded among hypothetical solutions, there would be infinitely many Mersenne primes. A bound on the number of smooth roots alone does not count these zero-cost non-smooth subtrees.

For any fixed finite set of tested odd primes W, take u to be a prime larger than every member of W and larger than 1000. For q in W that divides 2^(4u)+1, the order of 2 modulo q divides 8u and q−1 < u, so q = 17. Its valuation is one by LTE. This proves that the finite list of tested primes can miss all nontrivial seed roots when u is large. Moreover, on a hypothetical solution with u prime greater than 2·3^764−1, every possible smooth root lies below u and the same order argument makes 17 the only smooth root. Bounding a still requires a global argument on the non-smooth parts.

## Reproduction

Run `python verify_e764.py` in this directory and compare with `e764_sieve_output.txt`. The explicit witness data are in `e764_certificates.py`. This is an exact arithmetic certificate checked in Python, with the reduction from unitary perfection proved above. No Lean verification was performed.

Model `gpt-6.2-sol`.
