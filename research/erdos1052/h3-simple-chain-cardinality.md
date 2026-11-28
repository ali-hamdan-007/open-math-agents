# H3 simple-prime chains force at least fourteen repeated odd primes

Write `S` for the repeated odd prime support in the exact live H3 branch and
`P` for its simple odd prime support.  The branch assumptions give `5 ∈ S`, a
repeated prime `z ≥ 257`, and every simple prime is `1 (mod 3)` and at least 13.

For a simple prime `q`, exact unitary balance makes the relation
`q ∣ p + 1` injective upward on simple primes: two distinct simple parents
would contribute `q²` to the unitary divisor sum although `v_q(n)=1`.
Descending through simple divisors of `p+1` therefore terminates at a leaf,
and every simple prime lies on an ascending chain from a leaf.  A chain from
leaf `q` has reciprocal weight at most

`1/q + 1/(q-1) ≤ 25/(12q) ≤ ((25/12)(14/13))/(q+1)`.

At a leaf, every odd divisor of `q+1` belongs to `S`.  Unique factorisation,
the mod-3 parity filter, and the simple-chain estimate give an exact rational
upper bound for the total simple-prime weight.  The companion checker
partitions the unknown repeated support by its next prime, bounds all tails
monotonically, and closes a region when its total unitary abundancy is below
two.  It uses `Fraction` arithmetic throughout.

The independently reproduced run gives:

| `|S|` | Terminal regions | Abundancy upper bound |
| ---: | ---: | ---: |
| 2 | 1 | 1.318774 |
| 3 | 2 | 1.762050 |
| 4 | 6 | 1.923085 |
| 5 | 15 | 1.983785 |
| 6 | 45 | 1.990780 |
| 7 | 130 | 1.998810 |
| 8 | 411 | 1.999969 |
| 9 | 1,440 | 1.999883 |
| 10 | 5,517 | 1.999997 |
| 11 | 22,342 | 1.999998808842 |
| 12 | 95,620 | 1.999999946147 |
| 13 | 442,765 | 1.999999919926 |

Thus the exact H3 assumptions force `|S| ≥ 14`.  Sizes through ten use the
direct exact checker.  For sizes eleven through thirteen the accelerated checker
floors every nonnegative discount to a multiple of `2^-64`; it therefore
subtracts no more than the exact formula and remains a rigorous upper bound.
Its recursion is unchanged and exhaustive.  The estimate stops genuinely at
size fourteen: the fixed tuple
`(7,11,17,23,29,37,41,47,53,61,71,83)`, together with 5 and the distinguished
prime `z ≥ 257`, gives conservative upper estimate `2.014981908956`.  This is
an estimator barrier, not a counterexample.  The result is a
paper-and-exact-computation certificate, not yet a Lean theorem or official
checker verdict.

Run:

```text
python -u research/erdos1052/sieve/verify-h3-simple-chains.py
python -u research/erdos1052/sieve/verify-h3-simple-chains-conservative.py 11 12 13
```


