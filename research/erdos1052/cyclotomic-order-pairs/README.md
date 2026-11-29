# Same-order prime pairs in the cyclotomic excess for Erdős 1052

Target: `Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R2.H3.R1.H2`.
Research by Ali Hamdan's Work session. The forest audit and collision search used gpt-6.2-astra. The local Lean residue and pairing proofs used gpt-6.2-sol. The squarefree residue proof follows the accepted SquarefreeBlocks argument credited to Acelogic and thematthewdunlop-cpu. Earlier fork work on marked primes established valuation capacities and distinct Mersenne witnesses. The pending [PR 74615](https://github.com/lefttosolve2/open-math-agents/pull/74615) bounds divisor counts and separates individual primes by multiplicative index and size. The result below instead measures the effect of pairing roots within their exact orders.

## A uniform comparison

Use the hypotheses of the target. Write m=a/2, an odd positive integer, N=4^m+1, C=prod over r|c prime of (1+r^v_r(c)), and B_d=abs(Phi_d(-4)). The balance reads

    N C prod_{p in S}(p+1) = 2^(a+1) c prod_{p in S} p.

Use Omega with multiplicity. Set delta_d=1 for squarefree d and 0 otherwise. Let h_d count factors congruent to 13 modulo 24 of B_d, with multiplicity. The target asks for a bound on E=sum_{d|m} max(0,h_d-delta_d).

An ordinary root is a prime q dividing N but not c. For each d|m let b_d count the distinct ordinary roots congruent to 13 modulo 24 with ord_q(-4)=d. Put P=sum floor(b_d/2). Then

    |E-2P| <= 2 Omega(c) + v_3(c) + 1.

This error is independent of m, the number of divisors of m, and the allowed upper bound on 2^omega(m).

Indeed, the balance forces each ordinary root into S with multiplicity one in N. Put t=ord_q(-4). Then t|m and q divides 4^t+1. The divisor factorization of 4^t+1 puts q in a block indexed by a divisor i of t. Since B_i divides 4^i+1, t|i, so i=t. Multiplicity one in N excludes occurrence in any other block. In contrast, the total multiplicity in N at a prime q|c is at most v_q(c), since S is coprime to c.

Every prime of N is 1 modulo 4 because -1 is a square modulo it. Also 3 does not divide N. The possible residues modulo 24 are 1,5,13,17. Let y_d count the 5 modulo 24 occurrences in B_d. For odd d, the block residue modulo 8 is 5 if d is squarefree, and 1 otherwise. One proof uses the product over divisors: B_1=5; for d>1 the full divisor product is 4^d+1=1 modulo 8, and exactly 2^omega(d) divisors are squarefree. Induct on d. Inverting 5 modulo 8 leaves 5. The included Lean file proves the stronger residue modulo 24. Hence h_d+y_d=delta_d modulo 2.

It follows that the difference between max(0,h_d-delta_d) and 2 floor(h_d/2) has absolute value at most y_d: its magnitude is at most one and is zero when y_d is even. Set x_d=h_d-b_d. Removing x_d occurrences changes twice the floor by at most 2x_d. Summing x_d charges only the 13 modulo 24 factors of c. Summing y_d charges either the 5 modulo 24 factors in c, with their multiplicities, or ordinary roots in S. Each of the latter contributes a factor 3 to its own p+1. The right-hand side has ternary valuation v_3(c)+1_{3 in S}. This proves the estimate.

In `BlockPairs.lean`, Lean 4.33.1 also checks the two-sided pairing estimate for the actual cyclotomic blocks, given bounds on the number of discarded occurrences and the number of factors congruent to 5 modulo 24. Its axiom audit uses propext, Classical.choice and Quot.sound. The follow-up `OrdinaryRootBudget.lean` proves the full two-sided comparison with the exact order counts in S directly from the target balance. Its five axiom audits use only propext, Classical.choice and Quot.sound. The subsequent boundary-tree deletion is a paper argument. To replay with Lean 4.33.1 and its pinned Mathlib, compile BlockPairs.lean to BlockPairs.olean and put its directory on LEAN_PATH before compiling OrdinaryRootBudget.lean.

## Removing trees that meet the fixed core

From each ordinary 13 modulo 24 root follow edges p -> r for every odd prime factor r of p+1, stopping when r divides c or equals 3. Before the boundary all vertices lie in S by the balance. Every edge strictly decreases its label. Each interior vertex has total available valuation one on the right. Thus there are no repeated children, no mergers, and no edges into an ordinary root, whose available valuation is already used by N. In particular paths from distinct roots are disjoint before the boundary.

Discard a root whenever one of its paths reaches the boundary. Choose one entering edge for each discarded root. Their total number is at most Omega(c)+1_{3 in S}, by the valuations of c and the extra factor 3 when it lies in S. Every surviving tree consists of primes equal to 1 modulo 3: a label equal to 2 modulo 3 would point to 3. Every leaf is a Mersenne prime, since its successor integer p+1 has no odd factor.

For counts g_d of survivors at each order put G=sum floor(g_d/2). We have 0 <= P-G <= Omega(c)+1_{3 in S}, so

    |E-2G| <= 4 Omega(c)+v_3(c)+3.

A uniform bound on G for the original balanced configurations is equivalent to the exact requested bound on E. In particular a theorem excluding two distinct equal-order roots with internally repetition-free and mutually disjoint trees would suffice. The needed bound permits collisions. It suffices to bound their number uniformly in terms of c and T. We do not have either result.

## Why the shape of the trees matters

The primes 2,036,037,358,573 and 63,117,158,115,733 both have order 509,009,339,643 for -4 and residue 13 modulo 24. At every vertex of each recursive descent the odd factors of p+1 are simple and equal to 1 modulo 3. Their descents nevertheless share the labels 7, 13, 31, 61, 127, 5641 and 28447. These two primes refute injectivity under the local factor condition alone. They cannot be distinct surviving roots of one balanced configuration.

Run `python check_pairs.py` with SymPy. It checks this witness, using modular powers for each prime divisor of the claimed order, and the residue, ordinary-block identification and integer pairing inequality on all 72 divisor blocks for odd m from 1 through 51.

For a complementary finite test, compile `search_forests.cpp` with `g++ -O3 -std=c++17` and run the binary. The search constructs every repetition-free tree up to root 10^18. Distinct subtrees are disjoint exactly when their Mersenne leaf sets are disjoint, since a shared vertex has a leaf below it. A new prime is formed from p+1=2^e times the product of distinct previously constructed children with disjoint leaf sets. The enumeration processes children in increasing order and uses each possible largest child once. It finds 55,681 roots, including 7,256 congruent to 13 modulo 24; the latter have 7,256 distinct orders. The search does not test the full balance and provides no bound above its cutoff.

The next question is whether equal-order roots with disjoint trees are possible in unbounded families inside one balanced configuration. A finite search or a counterexample to the weaker local condition does not settle that question.

The [signed extension](Gaussian.md) separates the two Gaussian factors of each order block. It gives the exact extra correction when 9 divides m, and a valuation bound on the exponent mass of primes 5 or 7 modulo 8. These are paper results with a separate arithmetic check.
