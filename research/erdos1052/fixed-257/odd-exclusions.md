# Prime divisors excluded from the odd part of the dyadic exponent

Consider the sole repeated odd prime 257 leaf of Erdős 1052, where the exponent of 2 is $a=8u\equiv8\pmod {16}$ with $a\ge24$. The ordinary primes 3, 5, 7, 19, 31 and 223 divide $n$. The primes 13, 37, 61, 127, 151 and 1783 do not divide it.

Under these assumptions, 71 odd primes in the first column of `odd-exclusions.tsv` cannot divide $u$. The list includes every odd prime through 37. Consequently the least prime divisor of $u$ is at least 41 and $a\ge328$.

For a unitary perfect number the component identity is $2n=\prod_{p\mid n}(p^{v_p(n)}+1)$. Every odd prime divisor of $n$ other than 257 is simple. In particular, the components at 5, 19 and 223 respectively exhaust the valuations of 3, 5 and 7.

For each row let $d$ be its initial entry and $q_0,\ldots,q_t$ be the chain following it. If $d\mid u$, the quotient $u/d$ is odd, so $256^d+1\mid 2^a+1$. The modular-power certificate puts $q_0\mid256^d+1$, hence $q_0\mid n$. Each $q_i$ is an odd prime distinct from 257. Since $q_{i+1}\mid q_i+1$, induction using the component identity forces the whole chain to divide $n$. The final prime is either explicitly absent, contributes a second component to one of 3, 5, 7, or supplies a square of an odd prime other than 257. Each alternative contradicts the hypotheses.

Run `python check_odd_exclusions.py` next to the TSV. Trial division and four Lucas certificates check all primality assertions. Each Lucas certificate exhibits an element of order exactly $q-1$ modulo $q$ using a complete prime factorization of $q-1$. This proves primality since the unit group has order at most $q-1$, with equality only for primes.

These necessary conditions leave the requested upper bound for fixed $e=v_{257}(n)$ open. Paper argument and exact arithmetic by `gpt-6.2-astra`.
