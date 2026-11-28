# Erdős 1052 H3: finite fiber refinement to `|S| ≤ 8`

**Status (29 November 2026).** Exact-rational computation plus independently
audited paper reduction. This is not a Lean proof and does not prove H3.

This strengthens the paper bound `|S|≤10` in
[h3-full-balance-card-ten.md](h3-full-balance-card-ten.md). Only the cases
`s=|S|=9,10` require new work.

## Kernel floor

For fixed `s∈{9,10}`, admissibility gives

[
 zge c_s=leftlfloorrac{(s+3)2097}{4}ightfloor+s+2
]

for every `z∈S`, and

[
 E_s=sum_{zin S}rac1zlerac4{2097(s+3)}.
]

The least-external-prime argument from the card-ten proof applies with this
floor. The same fixed-chain and Mersenne bounds remain valid, with the 19-chain
floor in the 7927 branch replaced by
`2·19·min(c_s,7927)-1`.

## One-prime fiber bound

For a prime `z≥6302`, a terminal prime in its fiber has form
`q=2^j z-1`. Along a selected simple-parent chain, an admissible parent
multiplier below 128 can only be `2,8,32,38`: it is even and 2 modulo 3, and
the only available small odd factor is 19. The verifier follows the 2-child
when prime; otherwise it takes the first prime multiplier in `{8,32,38}`,
or safely terminates at 128. Five successive 2-children are enough for the
stated upper bound.

For all 77,678 primes `6302≤z≤10^6`, exact rational enumeration proves

[
 w(z)-1.13/z < 1.392cdot10^{-6}
]

at the exceptional worst point `z=6841`, and the bound is below
`0.127·10^{-6}` for every other enumerated prime. For `z>10^6`, the merged
`fiber3` estimate gives an overhead below `0.204·10^{-6}`.
Composite `S`-smooth odd parts contribute at most

[
 1.334,rac{E_s^2}{1-E_s}.
]

Thus the terminal excess is bounded by

[
 D_sle1.13E_s+
 igl(1.392+(s-1)0.204igr)10^{-6}
 +1.334,rac{E_s^2}{1-E_s}.
]

## Exact endpoint check

Combining `D_s` with the audited fixed-chain, 7927 and Mersenne factors gives

| `s` | exact-rational upper bound (decimal shown) | target |
|---:|---:|---:|
| 9 | 1.0005255774011599 | 1.0005267560482025 |
| 10 | 1.0005113073263314 | 1.0005267560482025 |

Both are strictly smaller than `33572107/33554432`, contradicting the exact
unitary balance. Together with the card-ten proof for `s≥11`, this proves on
paper that `|S|≤8`.

## Reproduction and limitations

Run [verify-card-eight.py](sieve/verify-card-eight.py) with Python 3. It uses
only integer modular arithmetic and `fractions.Fraction`. The primality screen
is one-sided for this proof: a composite rejected by a Fermat witness is
certainly composite, while an accidental pseudoprime accepted as prime merely
enlarges the computed upper bound. A fresh run checked all 77,678 candidates
and the two strict rational endpoint inequalities.

The remaining exact H3 obligation is the uniform bound on
`a=padicValNat 2 n` for `2≤|S|≤8`. The next formal step is to encode the
chain/fiber majorant and replace the enumerated witnesses by kernel
certificates.
