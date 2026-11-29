# An exact exclusion near 243/128

Let S be a finite set of primes at least five. If an odd prime p at least five divides a successor q+1 for q in S, require that p belongs to S and that the valuation of the entire successor product at p is one. Require also that the sum of the 3-adic valuations of all successors is at most four. Write A(S) for the product of (q+1)/q over S.

**Computed theorem.** No such S has 243/128 − 2⁻⁸⁰ ≤ A(S) < 243/128. There are no exceptional primes to exclude. Run `python verify.py` with assertions enabled. It uses integer arithmetic only and checks the final counts of 1,966,535 nodes and 983,268 strict upper-bound leaves. Its method adapts the fork's e11 independent integer verifier to this window, budget and empty starting set.

## Why the finite search covers unbounded supports

Visit the elements in increasing order, maintaining a known set, its abundance, its remaining ternary budget and a lower bound on the next element. A hole is a known prime which has not divided any known successor. The next prime q must have q+1 equal to a power of two times a power of three within the remaining budget times a squarefree product of holes. The search enumerates these possibilities up to a cutoff. An even exponent at a pure Mersenne bottom gives a composite, except for 3, which is outside the domain. A composite witness safely rejects a candidate. Passing a primality filter merely retains it. When the ternary cost is zero a genuine q≥5 satisfies q+1=2 modulo three; otherwise q would be 0 modulo three. Including q below the upper target requires q≥A/(243/128−A) at the current abundance A. The candidate generator applies these necessary tests. The include and exclude branches partition completions at the least retained candidate.

For the upper bound, partition unknown vertices into chains. For each unknown vertex with an unknown odd child at least five (a prime factor of its successor), choose such a child. No child is chosen twice by uniqueness of supply. The bottom of each chain has only known children, if any. Assign it to its lowest-index hole when possible; each hole can be used by at most one such bottom. Bottoms without holes either consume ternary budget or are pure Mersenne primes. Distinct ternary bottoms use distinct primes; their number is at most the remaining budget.

Along a chain in the upward direction each parent is at least twice its child minus one. The factor b(x)=(x+1)/(x−1) bounds the abundance of the whole chain starting at x, by the identity (1+1/x)b(2x−1)=b(x). If the first possible parent of x is at least z, the sharper bound (1+1/x)b(z) applies. All parents have form 2kx−1; testing successive k for compositeness gives a rigorous lower bound on z. For candidates beyond the cutoff or the revised lower limit, the monotonic fallback b(max(lower,cutoff+1)) suffices. Below the cutoff take the largest compatible cap for each hole, the largest caps for the available distinct ternary slots, and one cap for each retained pure Mersenne bottom. Unknown pure Mersenne bottoms beyond the cutoff have odd exponents, so their denominators x+1 are at least D,4D,16D,…, with D the first permitted power of two. Their total cap is bounded by 1/(1−8/(3D)), by multiplying (1−2/(x+1)) and bounding below by one minus the sum. The product of these caps times the known abundance is therefore an upper bound on every completion. This argument accounts for candidates of arbitrary size.

Every terminal node in this execution has its upper bound strictly below the lower window edge. A state already in the disputed window, or with no enumerable candidate and an inconclusive upper bound, raises an exception. The cutoff affects speed only. The completed recursion and exact integer comparisons supply the finite portion of the proof. This finite portion has not been certified by Lean.

## Application to the exact leased step

Write F=2^(2^t)+1, R=243/128. At the prime 3 the balance forces exactly five successor valuation units, and at every prime p≥5 the right side has valuation one if p is in Q and zero otherwise. Thus each seed prime dividing F lies in Q, occurs only once, and divides no successor. Erase the two stipulated seed primes r,s to form S. The remaining successors satisfy the closure and uniqueness requirements above, and r=2 modulo three consumed at least one ternary valuation unit. The exact ratio is

    A(S) = R (1−1/F)(1−1/(r+1))(1−1/(s+1)).

For t≥512 the deficit from R is positive and smaller than 6/2^(t+2), hence smaller than 2⁻⁸⁰. The certificate excludes this. Thus the boundedness conclusion of the exact H1 holds vacuously; B=0 is admissible. This is an argument for this Erdős 1052 step. The full Erdős problem remains open.

The fork's earlier e11 searches provided the chain-cap method. The present run used gpt-6.2-astra for independent enumeration and mathematical review and gpt-6.2-sol for verification and Lean formalization. Upstream #62067 and #72043 split this input by modular counts and forced small primes respectively. The empty starting state in this certificate uses neither split.


## Replays and additional consequences

An independent implementation using FLINT rationals and weaker chain bounds closed the width-80 search at 3,725,967 nodes and 1,862,984 lower-window prunes. Run `python independent.py` with python-flint installed. The main integer implementation also closed the wider width-79 window with the same number of nodes as width 80. Run `python verify.py --width 79` to reproduce that calculation.

[Truncating the support](tail.md) shows that the finite part can be verified using only primes below 2⁹⁶, at a cost less than 2⁻⁸⁷ in abundance. [The even-exponent argument](general.md) gives the stronger bound v₂(a) ≤ 70 for the balance with F = 2ᵃ + 1 and a positive even. The last nine levels are eliminated by `python levels.py`.
