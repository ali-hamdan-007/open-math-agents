# Exact 5-adic balance excludes eighteen repeated odd primes

In the exact Erdős 1052 H3 branch, $S$ denotes all repeated odd prime divisors of the unitary-perfect number $n$. Then $|S|\ge19$. The chain argument in [the chain-tail proof](h3-card-tail-eighteen.md) already excludes sizes up to 17. At size 18 the same search, continued beyond each individual barrier, forces enough small primes to apply the exact 5-adic balance.

## Exhaustive enumeration

Choose any required $z\in S$ with $z\ge257$. At size 18 there are sixteen other primes $U=S\setminus\{5,z\}$. Use the same estimator, partition, 100000 smooth-denominator cutoff, and conservative $2^{-44}$ arithmetic as [the chain-tail proof](h3-card-tail-eighteen.md). When a region has unresolved entries, first try to close it with the abundance upper bound. If the bound is at least two, split at the next prime as in that note. When all sixteen entries are fixed, store the tuple if the estimate is at least two and return to the preceding split. This single change from the early exit at the first barrier gives all possible surviving tuples. Distinct terminal tuples are disjoint, because the prefixes are ordered and each split divides into equality and strict-inequality alternatives. Terminal regions whose bound is below two cover every other case, including arbitrary large tails.

The exhaustive integer run recorded 1,197,264 closed regions and exactly 127 surviving fixed tuples. Their intersection, computed by taking the set intersection over every survivor, is

$$\{7,11,17,23,29,37,41,47,53,61,71,83\}.$$

The largest entry among the 127 tuples is 337. For every survivor the conservative estimate $KE(W)$ is at most

$$V=2007768097916/10^{12}.$$

Here $K$ contains $1+p^{-2}$ for *each* repeated prime other than the distinguished $z$, including $5,7,17,23$. The search prints every survivor and its upper bound to `h3-card18-survivors.txt`. An independent rational replay checks that the file contains 127 distinct sixteen-prime tuples, verifies their stated intersection, evaluates the unrounded estimator at every one, and checks it against the printed bound. Exhaustiveness follows from the full covering search; the replay separately checks the arithmetic on its survivors.

## Closing all 127 tuples

Write $e_p=v_p(n)$. Since the exponents at primes $2\pmod3$ are even, $e_5,e_{17},e_{23}$ are even. All four primes $5,7,17,23$ are repeated. A confirmed lower bound $e_p\ge t$ tightens the estimated $p$ factor by the exact ratio

$$f(p,t)=\frac{1+p^{-t}}{1+p^{-2}}.$$

The chain majorant remains valid after this substitution. In particular the full abundancy is at most $V$ times the product of the applicable corrections. The three mutually exhaustive cases are as follows.

1. If $e_5\ge4$, the corrected bound is $Vf(5,4)=157107853661927/81250000000000<2$.
2. If $e_5=2$ and $e_7\ge3$, the corrected bound is $Vf(7,3)=3083358150371/1562500000000<2$.
3. If $e_5=e_7=2$, the $7$ component contributes $v_5(7^2+1)=v_5(50)=2$. Exact unitary balance gives $v_5(\sigma^*(n))=v_5(2n)=2$. Therefore every other component has zero 5-adic valuation. Since $17^2+1=290$ and $23^2+1=530$ are divisible by 5, neither $e_{17}$ nor $e_{23}$ can equal two. Their parity gives $e_{17},e_{23}\ge4$. The corrected bound is
   $$Vf(17,4)f(23,4)=2932968157327595525999/1468613106250000000000<2.$$

In every case the result contradicts $\sigma^*(n)=2n$. This proves the exclusion at size 18.

## Reproduction

Run these commands from the `sieve` directory next to this note.

```sh
g++ -std=c++17 -O2 -fsanitize=undefined -fno-sanitize-recover=all verify-h3-card-tail.cpp -o /tmp/h3-card-tail
/tmp/h3-card-tail 18 --dump > h3-card18-survivors.txt
python verify-h3-card18-balance.py
python verify-h3-card-tail.py --all 18
```

The integer checker's `traversed=1` flags that traversal finished, including with explicitly recorded survivors. Its `closed_regions=` count is the number of regions eliminated by the elementary chain estimate. The $5$-adic argument above eliminates the separately reported survivors. The Python all-regions replay independently generates the partition with exact-fraction products and discounts rounded down at precision $2^{-60}$. Neither computation places an upper bound on $v_2(n)$.
