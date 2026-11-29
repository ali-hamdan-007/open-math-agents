# A fixed-cardinality obstruction for Erdős 1052

Target: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R4.H2.

**Scope.** Every constructed integer has σ*(n)>2n. Consequently it fails IsUnitaryPerfect and furnishes no counterexample to H2. The result concerns exactly which weaker balance conditions can hold simultaneously.

Let P be the set of odd primes occurring to exponent one in n and S the set of odd primes occurring to exponent at least two. Write a = v₂(n). For a prime p, exact balance means vₚ(σ*(n)) = vₚ(2n), where σ* is the sum of unitary divisors.

**Proposition.** With |S| fixed at 2, there are examples with arbitrarily large |P| and a satisfying all the numerical and support conditions of H2. They satisfy 2 < σ*(n)/n < 3, both repeated-prime balances, the dyadic balance, and every simple-prime balance except at one prime h. At h the expected valuation is one and the actual valuation is zero. Both n and σ*(n) are coprime to 3. Alternatively, with |S| fixed at 60139, the examples can also be required to have exact balance at *every* prime at most any independently prescribed cutoff B. The examples violate unitary perfection. They isolate a gap in replacing the full equation with local valuations.

## Finite core

Use the finite set C reproduced by verify_core.py. It consists of 196651 primes congruent to 1 modulo 6, the largest being 11275609. Put

    b_s = Σ_{q∈C} v_s(q+1),    T = b₂ = 384682,    V = Π_{q∈C}(1+1/q).

For every s in C, b_s ≤ 1. Let D₀ be the odd primes outside C with b_s > 0. There are 60138 such primes, including 5 and excluding 3. The checker generates the set by the earlier greedy abundance sieve, then trial-factors every q+1 independently to obtain all the valuations. The integer register F=2305843110707114378 and scale W=2⁶⁰ give

    2 < F/W ≤ V < F/(W−196651) < 2.01.

Indeed, each intermediate flooring loses less than one unit and subsequent multiplication amplifies a loss by at most V. Summing the losses proves the upper bound.

## Construction

For the first claim take D={5} and prescribe no outside cutoff. For the second take D=D₀ and fix B arbitrarily. Let U contain C, D and, in the second case, every odd prime from 5 through B. Define L as a positive multiple of 8 and of all s−1 for s in U. Let E be an arbitrarily large multiple of L with E > max_{d∈D} b_d. Choose t arbitrarily large with

    a = |D| + T + t + 1 ≡ 0 (mod L).

The repeated prime powers will be dᴱ for d in D and r³ for one new prime r. The simple primes will be C, t padding primes p_i, and h. The two cases thus have precisely 2 and 60139 repeated primes, respectively.

Choose p_1,...,p_t in increasing order. Each is 1 modulo 12, all primes of U and all earlier p_j. Each exceeds 2ᵃ+1, every dᴱ+1, max(C)+1 and B (when prescribed). Increase their lower bounds as necessary to make their total reciprocal mass arbitrarily small. All are primes by Dirichlet's theorem applied to the indicated reduced progression.

Next choose a prime r larger than all preceding primes and their components, with r≡1 modulo 12. For every d∈D, impose

    r ≡ −1 + d^(E−b_d)  (mod d^(E−b_d+1)).

For every q∈C with b_q=0 and every padding prime p_i, require r≡s−1 modulo s², taking s equal to that prime. For all remaining s∈U impose r≡1 modulo s. All moduli from distinct odd primes are coprime, all their primes are at least 5, and all specified classes are units. The Chinese remainder theorem and Dirichlet's theorem apply. Since r³+1=(r+1)(r²−r+1) and r²−r+1≡3 modulo any s dividing r+1, these choices prescribe exactly E−b_d units at d, one at each of the indicated simple primes and zero at each remaining s∈U. Make r large enough that its abundance factor is arbitrarily close to one.

Finally choose a prime h greater than 2r³+1 and all previous prime-power components, with

    h ≡ r³−1 (mod r⁴),   h ≡ 1 (mod 12, all s∈U, all p_i).

Here the comma-separated moduli each specify the residue 1. These are compatible reduced classes. Then h+1 supplies exactly three units at r. It contributes zero valuation at every other odd prime already selected.

## Verification

The seed 2ᵃ+1 supplies zero valuation at every s∈U by Fermat's theorem. The same holds for dᴱ+1 at its own base and at every other s∈U. By size these factors and the original simple factors supply no padding prime, r or h. Earlier padding factors are smaller than later padding primes and later padding primes are 1 modulo earlier ones. The finite core, the chosen r³+1 component, and the last h+1 component therefore supply exactly the required valuations at D, C, all p_i and r. All earlier components are smaller than h, and h does not divide h+1. Thus h is the only internal prime with a valuation defect.

Every dᴱ+1 contributes one unit at 2 because E is even. The same holds for r³+1 and h+1 and each p_i+1 by choice of residues. The seed is odd. The total valuation at 2 is |D|+1+T+t+1=a+1 as required. All components are 2 modulo 3 because a,E are even and the remaining odd bases are 1 modulo 3. In particular 3 divides neither n nor σ*(n).

In the second construction the original q+1 have all their prime factors in {2}∪D∪C. At any odd prime from 5 through B outside n, all other components have zero valuation by the congruences. Two and three were accounted for above, giving exact valuation at every prime through B. The cutoff may be chosen independently of the desired lower bound for |P|. This does not assert exactness through a prescribed function of the resulting a.

All examples have 5 in S, so the requirement that every member of S be at least 128 fails. The conditions a≥2000, |P|≥2000 and n>10⁷⁸⁹⁴ hold for large t. The abundance exceeds 2 because of C. Along a sequence, increase E and the new primes so that a→∞ and t/min(p_i)→0. The product of all the other abundance factors tends to 1, giving σ*(n)/n→V<2.01. In particular the upper bound 3 holds eventually. There is at least one exterior prime factor of h+1 because its part supported on n is 2r³ and h+1>2r³. In lowest terms σ*(n)/(2n)=J/h with J>h, gcd(J,h)=1, and every prime factor of J outside n.

## A finite-prime reduction for the exact target

Let k=|S|≥2. The checked lemma small_member_of_failure in SmallRepeatedPrime.lean gives a member p of S with p<526k(k+3). Indeed, if all z∈S are at least 526k(k+3), they meet both explicit size conditions and each reciprocal of the displayed ratio is at least b=1−1/(526k). Bernoulli gives bᵏ≥1−1/526=525/526>2097/2101. This implies the required product bound and contradicts the hypothesized failure. The second checked lemma takes the maximum over the remaining finite choices of p. It reduces H2 to a bound for each fixed pair (k,p) with p a specified member of the repeated support. A uniform estimate on each such infinite fiber is still required.

## Relation to the published finiteness result

Theorem 4 of Subbarao and Warren, *Unitary Perfect Numbers*, fixes the total number of distinct prime factors. For these even n that count is 1+|S|+|P|. Its finiteness cannot be invoked at a uniform total count before bounding |P|. Conversely, on the H2 class the desired simple-count bound would give finite fibers for each fixed |S| by a finite union over total prime counts. This equivalence emphasizes what remains to prove. The exact unitary equation must force the last internal or external balance in a way that the local hypotheses above do not.

Subbarao and Warren, Canadian Mathematical Bulletin 9 (1966), Theorem 4, p. 153: https://doi.org/10.4153/CMB-1966-018-4. Dirichlet's theorem in the form used above: https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/mit18_785f21_lec18.pdf.
