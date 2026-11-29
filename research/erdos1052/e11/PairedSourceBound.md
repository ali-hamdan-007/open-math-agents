# A uniform bound for the paired-source branch

This note proves the exact H2 target with the explicit bound `k < 2^105`.
The mathematical reduction uses the normalized support, source separation,
ordinary squarefreeness and payment lemmas inherited by the target.  The final
finite support exclusion is an exact rational computation.  It is not yet an
end-to-end Lean proof or an official checker verdict.

Put `a = 2^k - 1` and `R = 6561/4096`.  Let `Q` be the normalized ordinary
support.  The inherited hypotheses give total ternary successor cost at most
seven (exactly six in the even-index case),
the inclusions `5, 11, 19, 31`, the exclusions `3, 7, 17, 67, 83, 331, 661`,
ordinary closure and uniqueness, and two distinct negative ordinary binary
roots `z,w`.

## 1. Even indices are impossible

Suppose `k = 2h` is even.  The inherited restrictions give `h` odd and
`3 ∤ h`.  Then `a = 3u`, with

`u = (2^h - 1) ((2^h + 1)/3)`.

The displayed factors are coprime and both exceed one, so `omega(u) >= 2`.
For every squarefree divisor `d` of `a` other than `1` and `3`, the block
`Phi_(2d)(2)` is 3-free, is 3 modulo eight, and is coprime to the other such
blocks.  The direct/indirect payment lemma assigns to each block a distinct
negative payer different from 5.  There are only five available non-5
payments, whereas the number of these blocks is

`2^(1 + omega(u)) - 2 >= 6`.

This is a contradiction.  Hence every surviving index is odd.

## 2. An odd index is a prime or a prime square

For odd `k`, the squarefree cyclotomic blocks give `omega(2^k - 1) <= 2`.
If two distinct odd primes `p < q` divide `k`, then `M_p = 2^p-1` and
`M_q = 2^q-1` are coprime divisors of `M_k`.  Since the latter has at most
two prime divisors, each is a prime power.  A Mersenne number at an odd prime
exponent cannot be a proper prime power: its residue is 7 modulo eight, so a
putative exponent is odd, and factoring `x^e+1 = 2^p` leaves a nontrivial odd
factor.  Thus `M_p` and `M_q` are prime.

Now set `C = M_(pq)/(M_p M_q)`.  A common prime of `C` and `M_q` would divide
`p`, which is impossible by Fermat's theorem.  A common prime of `C` and
`M_p` can only be `q`; if `q | M_p`, LTE gives it exponent one in `C`.
But

`C > 2^(pq-p-q-1) > q`,

so `C` has a third prime divisor, contradiction.  If `p^3 | k`, the three
successive quotients `M_p`, `M_(p^2)/M_p`, and `M_(p^3)/M_(p^2)` are
nontrivial and pairwise coprime.  Their possible common divisor is `p`, while
Fermat gives `p ∤ M_(p^3)`.  This again produces three prime divisors.
Therefore `k = p` or `k = p^2` for an odd prime `p`.

## 3. The two source roots are large

Let `r` be an ordinary binary root.  Its order `ord_r(-2)` is an odd divisor
greater than one of `a` and also divides `r-1`.  Choose a prime `q` dividing
that order.  Then `2q | r-1`.

If `k=p`, every prime `q | M_p` has `ord_q(2)=p`, hence `q >= 2p+1`.
If `k=p^2`, the coprime factors `M_p` and `M_(p^2)/M_p` together with
`omega(M_(p^2)) <= 2` force `M_p` to be prime by the preceding prime-power
lemma.  A prime divisor `q` of `M_(p^2)` then either has order `p^2`, giving
`q >= 2p^2+1`, or equals `M_p`, which is larger than `2p^2+1` for `p>=11`.
Thus for either shape, once `k>=2^105`,

`r >= 4k+3`.

In particular this holds for `z` and `w`.

## 4. The exact cost-five exclusion

Erase `z,w` and put `T = Q \ {z,w}`.  Binary-source separation preserves
ordinary closure, uniqueness and squarefreeness, and the fixed inclusions and
exclusions survive because `z,w>31`.  The remaining ternary cost is at most
five.  Exact normalization gives

`P(T) = R / ((1+2^(-a))(1+1/z)(1+1/w))`.

For `k>=59`, `2^(-a) < 1/(16k)`.  Using `z,w >= 4k+3`,

`0 < R-P(T) < R(2^(-a)+1/z+1/w)
              < (59049/65536)/k < 1/k`.

Hence `k>=2^105` puts `P(T)` strictly between `R-2^(-105)` and `R`.

The exact checker `verify_final_cost_five.py` exhausts every closed ordinary
support of cost at most five in that interval with the inherited base and
bans.  It terminates normally with 2,036,753 nodes and 1,018,377 strict
rational upper-bound leaves, and no unresolved leaf.  Candidate cutoffs do
not bound a true vertex: unlisted ordinary and ternary terminals are restored
by monotone Graham caps, and omitted dyadic terminals by the first unused
power-of-two tail.  A missing case raises an exception rather than being
accepted.

Therefore no target witness has `k>=2^105`, proving the required uniform
bound.  Two reruns with the narrower windows `2^-200` and `2^-500` return the
same complete node and leaf counts.  An independently implemented search is
recorded separately when its run completes.
