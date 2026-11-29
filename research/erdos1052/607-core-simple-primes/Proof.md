# Forced simple primes in the simultaneous 223 and 607 branch

For the exact target `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3`, let a be the valuation at 2, S the repeated odd prime support, and s its cardinality. A simple prime has valuation one. Then

* At least one of 3967 and 8191 is simple.
* If s ≥ 10, then 3967 is simple.
* If s ≥ 19, then 3967 is simple and exactly one of 7933 and 8191 is simple.

Run `python verify.py` beside `core.py` (standard Python). The output is in `results.txt`. This exact rational certificate adapts the chain estimates from the distinct 991/1783 branch. No uniform bound on a follows yet.

## Budget and Fermat factor

Put T = 4/[2097(s+3)] and m = ceil(1/T+s+2). The rational budget dominates one plus the sum of (s+3)/(p-s-2) over S, so each repeated p ≥ m and the sum of 1/p is at most T. Already at s = 2 the minimum m is 2626. Hence all of B = {3,5,7,19,31,223,607} are simple, and the target implies that every other simple odd prime exceeds 2100. By the unitary perfect identity every odd prime divisor of each component divides n. Each simple prime has total incoming valuation one. The components of 5,19,223,607 use the simple valuations at 3,5,7,19 respectively. Thus every other simple odd prime q is 1 modulo 6 and q+1 avoids these four occupied primes.

Write t for the 2-adic valuation of a. Since 128 divides a and a ≥ 48, t ≥ 7 and a ≥ 128. The Fermat number F(t) = 2^(2^t)+1 divides 2^a+1 and equals 2 modulo 3. Some prime r dividing F(t) is 2 modulo 3. Its order for the base 2 is exactly 2^(t+1), excluding 5. Hence r is repeated by the occupied 3 valuation. Moreover r is 1 modulo 8 and 2 is a quadratic residue at r, so 2^(t+1) divides (r-1)/2. Thus r is 1 modulo 512. Enumerate such primes through L = 4,000,000 by successive squaring of 2^128 modulo r, stopping at t < v₂(r-1). The only pairs (r,t) are (114689,12), (974849,11) and (2424833,9). In particular r differs from every mask-mandated repeated child, each at most 8191. At s = 2, writing p for the other repeated prime, the thick lower bound gives (1+5/p)(1+5/r) > 5001/5000. Consequently p ≤ 31969 in general and p ≤ 25157 when t is outside {9,11,12}.

## Sieve and simple chains

For each simple odd prime q with a simple odd factor of q+1, choose one such factor as its child. Each child can be used at most once and edges strictly decrease, giving a partition into chains. The fixed chains cover B with open ends 31,223,607. Each other chain begins at a prime 2^j u-1 where u is S-smooth, possibly 1. We call the sum of reciprocals along a chain its weight.

The weight of a chain starting at q is at most 2/(q-1), since any parent p satisfies p-1 ≥ 2(q-1). At q equal to 1 modulo 6, possible parents above 2100 lie in the progression 2q-1,8q-1,14q-1,…. Take the maximum of 1/p plus the recursively bounded continuation over eligible p ≤ L. Include 2/(p₀-1) for the first address above L. This bounds the entire continuation, since every subsequent address has a smaller universal bound.

The simple sieve initially marks primes equal to 1 modulo 6 above 2100 and the core B. Remove large successors of occupied valuations. For each odd prime h < m in increasing order, remove addresses q > 2100 with h² dividing q+1 and, if h is already impossible as simple, addresses with h dividing q+1. Indeed h cannot be repeated, and h < q. Mask-specific occupied valuations and absent simple factors give further safe deletions.

By trial division the pure Mersenne starts above 2100 and below 2^31-1 are confined to 8191,131071,524287. The sum for exponents j ≥ 31 is bounded by 2^-28, from 2/(2^j-2) ≤ 2^(2-j). For any S-smooth u > 1, the parity of j in a large simple start 2^j u-1 is fixed by u modulo 3. Set k = m/(m-1), C = 4k/3. The full chain is bounded by 2k/(2^j u), so summing over j gives C/u, or C/(2u) for u equal to 2 modulo 3. For a singleton u = p, the sieve and recursive tails give a sharper weight w(p). Once d = 2^j p exceeds L+1, the remaining sum is bounded by 8/[3(d-2)].

Writing x for the sum of 1/p over S, the reciprocal sum of higher powers and mixed smooth products is at most (k/(1-kT)-1)T. Indeed the product of p/(p-1) is at most 1/(1-kx), and the mass in question is that product minus 1+x. Thus the non-singleton chains, together with the repeated components, contribute at most R = C(k/(1-kT)-1)T + T/m.

## Eight simple-prime decisions

Consider the simple status of 3967,7933,8191,16381,19423,37633,63487,63463. Verify each is prime, factor its entire successor, and enumerate all masks. For every selected prime its odd successor factors outside B and the selected primes are mandatory members of S. Reject violations of m, T or capacity one at a simple child. Multiply the exact abundances of B and the selected simple primes to obtain V. If V ≥ 2, there is an excess since the dyadic factor exceeds one. Otherwise the remaining components must have total reciprocal weight at least 1-V/2, using the elementary product bound by the reciprocal of one minus total weight when that weight is below one.

The basic upper estimate sums continuations of the open tips, the remaining pure Mersenne chains, 2^-128, R and CT. Only one selected supplier, 37633, has two distinct odd children (31 and 607). Choose either edge there. Both children are occupied and admit no other supplier, and only the tip at 37633 continues. More generally, the unpaid chains are continuations of open ends together with chains having no paid node. For the latter it is safe to remove paid nodes when bounding weights. This also applies when a selected node with a mandatory repeated child starts a chain, since its continuation was already counted from its open end.

To sharpen CT at fixed s, charge mandatory repeated weights individually in the mask-specific sieve. For other singletons below P = 250100 enumerate w(p) using the less restrictive sieve banning only the simple exclusions common to the tested masks. If D is the remaining reciprocal budget, omit p with 1/p > D. For ℓ available slots and any nonnegative λ, an upper bound is λD plus the ℓ largest entries of the list of w(p)-λ/p, padded with ℓ copies of max(0,C-λ)/P for the unenumerated primes. The contributions of actually chosen primes satisfy this inequality termwise after subtraction of λ/p. One may also pay separately for the Fermat factor r above and use one fewer slot, leaving D untouched. Its charge is the maximum of the three finite weights and C/(2L), using its residue 2 modulo 3. Take the smaller of these bounds and CT.

At s = 2,3,4,5 exclude masks with neither 3967 nor 8191 simple. A single coarse check uses the threshold s = 6 for every s ≥ 6. At s = 10,11,12 exclude masks without 3967 simple, and use a coarse threshold at s = 13. A last coarse threshold at s = 19 excludes masks failing the third conclusion. At each coarse threshold freeze the minimum, sieve, and bounds T,C,R at that endpoint. They give valid relaxations for every larger s since m increases and all three numerical allowances decrease. The slot-dependent bound is used only for individual cardinalities.
