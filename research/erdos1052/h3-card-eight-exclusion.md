# Erdős 1052 H3: exclusion of the eight-prime kernel

**Status (29 November 2026).** Paper reduction and exact finite arithmetic,
independently reproduced by a separate `gpt-6.2-astra` verifier. No Lean
replay or official verdict.

This note continues
[h3-full-balance-card-eight.md](h3-full-balance-card-eight.md), which already
proves `|S|≤8` on paper. We exclude equality.

## Split at 6841

For `s=8`, admissibility gives the repeated-prime floor 5777 and reciprocal
mass

[
 E=sum_{zin S}rac1zlerac4{2097cdot11}.
]

The fiber-chain estimate is evaluated separately according to whether
`6841∈S`.

If 6841 is absent, use slope 1.10 in the one-prime fiber majorant. Exact
enumeration through `10^6`, followed by the analytic high-prime tail, gives

[
 Dle 194.535142317244cdot10^{-6}.
]

The worst 19-supplier continuation begins at `p=254257), with excess
`6.39118684831403·10^{-6}`.

If `6841∈S`, the remaining reciprocal budget is
`E-1/6841<1/36000`. Use slope 1.056 for the other seven fibers and treat
6841 separately. The exact terminal allowance is

[
 Dle 197.377055142326cdot10^{-6}.
]

The reciprocal budget forces every other repeated prime above 36723. The
successor closure leaves only 7927, 8191 and 13681 as additional possible
simple primes below 16381. A finite parent check then puts any simple supplier
of 19 at least 622477.

## Exact contradictions

In each branch, combine the appropriate terminal allowance with the same
fixed-chain, Mersenne and 7927-chain factors used in the preceding notes.
The exact rational products lie below `33572107/33554432`. The smaller
strict margin is

[
 9.423809961842743cdot10^{-7}.
]

The 6841-present branch has margin
`1.279010285376036·10^{-6}`.

The absence of 7927 does not require the open PR #42046: the generic parent
recursion, allowing the unlocked 991 factor and excluding the candidate
`p=7927`, gives upper product `1.000423120378863`, with margin
`0.000103635669339678`.

Therefore `|S|=8` is impossible. Together with the earlier work, every H3
witness satisfies

[
 2le |S|le7.
]

## Remaining obligation

This does not bound `a=padicValNat 2 n`. The full H3 target remains open for
kernel sizes two through seven. Formalization should first isolate the
one-prime fiber majorant and replace the finite factor screens by kernel
certificates.
