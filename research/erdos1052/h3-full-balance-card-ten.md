# Erdős 1052 H3: full-balance bound `|S| ≤ 10`

**Status (29 November 2026).** Paper proof independently audited. This note has not
yet been replayed in Lean and is not an upstream submission. It strengthens the
checker-accepted `|S| ≤ 14` reduction in PR #42046, but it does not prove the
uniform exponent bound H3.

Contributors: Ali Hamdan; proof search by `gpt-6.2-astra`; independent audit by
a separate `gpt-6.2-astra` worker.

## Setting

Use the exact hypotheses of
`Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3`.
Put

- `a = padicValNat 2 n`;
- `S` for the repeated odd primes and `s = |S|`;
- `P` for the simple odd primes;
- `Y(x)=(x+1)/x` and `B(x)=(x+1)/(x-1)`;
- `C={3,5,7,19,31,223,991,1783}`.

We prove that `s ≥ 11` is impossible.

## Kernel mass

The admissibility factor is

[
  rac{z+1}{z-s-2}=1+rac{s+3}{z-s-2}.
]

Since the product of these factors is at most `1+4/2097`, each factor is at
least one, and `s+3 ≥ 14`, the standard product-to-sum estimate gives

[
  sum_{zin S}rac1zle e:=rac4{14cdot2097},
  qquad zge7352.
]

Every member of `C` is therefore simple. The merged `setup7` identity gives

[
 (1+2^{-a})rac{K'}Kprod_{pin P}Y(p)=2,
 qquad
 1lerac{K'}Kle1+rac1{2097cdot2100}.
]

The second estimate is the merged `kk_bound`/core admissibility estimate.

## Simple-prime chains

The merged `facts` package says that every odd prime divisor of `p+1`, for
`p∈P`, lies in `P∪S`. A simple divisor can be supplied only once among all
successors. Hence the divisors

[
3,5,7,31,223
]

are locked by the known suppliers `5,19,223,991,1783`, respectively. Every
simple prime other than 3 and 5 is 1 modulo 3.

There is no additional simple prime in `[1899,7352)`. Indeed, take the least
one. Its smaller odd successor factors can only be in
`{19,991,1783}`: repeated factors are at least 7352, occupied factors cannot
be reused, and an additional smaller simple factor contradicts minimality.
Thus `p+1=2^j d` with `d∈{1,19,991,1783}`. The cases `j≤13` contain no
prime in the interval, and larger `j` exceed it.

Choose a simple odd divisor `g(p)` of `p+1` when one exists. These edges
strictly decrease. The unique-supplier property makes the resulting chains
disjoint. The merged `path_bound` gives

[
 prod_{	ext{one chain}}Y(p)le B(c)
]

when `c` is the least member. More sharply, if the first possible predecessor
is at least `L`, its tail costs at most `B(L)`.

The three fixed chains start at 3, 7 and 31 and contain `5,19`, `223,1783`
and `991). Their initial product is

[
 rac{67108864}{33572107}.
]

The remaining tails are bounded by

[
T_1=B(279375)Y(7927)B(2000000)B(228223)
]

when `7927∈P`, and by

[
T_0=B(37657)^2B(228223)
]

otherwise. Here `7927+1=8cdot991`, so `7927` is in the 991-chain.

## Finite parent certificates

For each row below, enumerate `p=2kd-1` below the stated cutoff. Reject a
candidate if it is composite; if an odd divisor of `p+1` lies outside
`C∪[7352,infty)`; if a locked core divisor is reused; or if a simple core
divisor occurs squared. The survivor set is empty in every row.

| child `d` | first possible parent | exception or condition |
|---:|---:|---|
| 19 | 279375 | 991 already locked by 7927 |
| 19 | 37657 | unconditional alternative |
| 991 | 37657 | except the known parent 7927 |
| 1783 | 228223 | unconditional |
| 7927 | 2000000 | when 7927 is present |
| 8191 | 262111 | except 16381 |
| 16381 | 622477 | unconditional |
| 131071 | 4194271 | unconditional |
| 524287 | 1048573 | unconditional |

This is a finite exact-integer certificate; it should be preserved as an
explicit `decide`/interval certificate when formalized.

## Terminal chains

For Mersenne roots through exponent 30, the relevant primes are
`3,7,31,8191,131071,524287`; 127 is forbidden, and the exponent
11, 23 and 29 candidates are composite. The extra Mersenne-chain cost is at
most

[
M=Y(8191)Y(16381)B(622477)
  Y(131071)B(4194271)
  Y(524287)B(1048573)rac{2^{29}}{2^{29}-1}.
]

For exponents at least 31, use
`B(2^j-1)=1/(1-2^{1-j})` and bound the product by
`1/(1-sum_{j≥31}2^{1-j})=2^{29}/(2^{29}-1)`.

For a nontrivial `S`-smooth odd part `u`, the merged
`fiber3`/`nleaf3` part of `masterU` charges at most

[
 rac4{3u-4}quad(uequiv1mod3),qquad
 rac2{3u-2}quad(uequiv2mod3).
]

Both are at most
`[4·7352/(3·7352-4)]/u`. The sum of `1/u` over nontrivial
`S`-smooth `u` is at most `e/(1-e)`, by the multivariate geometric
series. Therefore

[
 Dle rac{4cdot7352}{3cdot7352-4}rac e{1-e},
 qquad
 prod_{	ext{non-Mersenne terminal chains}}Y(p)lerac1{1-D}.
]

## Contradiction

The exact balance forces

[
 rac{33572107}{33554432}
 le
 (1+2^{-128})
 left(1+rac1{2097cdot2100}ight)
 rac{M T_i}{1-D}.
]

The larger right side is the `T_1` branch. Exact rational evaluation gives

[
 1.00052342706953
 <
 1.00052675604820
 =
 rac{33572107}{33554432}.
]

This contradiction proves `|S|≤10`.

## What remains

The exact H3 exponent bound is still open for `2≤|S|≤10`. The next formal
deliverable is a Lean theorem encapsulating the chain decomposition and the
nine finite parent certificates. Do not submit this note as H3, and do not
duplicate PRs #42046 or #42322.
