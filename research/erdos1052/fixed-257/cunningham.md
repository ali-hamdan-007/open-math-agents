# Odd divisors of the exponent of 2

Under the hypotheses of the fixed-257 leaf, write a=8u with u odd and u≥3. Every odd prime below 191 is excluded from u. In particular a≥1528. The two supplied lists exclude 87 distinct prime divisors in total. The fixed-e problem asks for an upper bound on a.

If an odd prime d divides u, then 256^d+1 divides 2^a+1, which is an odd divisor of 2n and hence divides n. The witness list gives a divisor of 256^d+1, checked by modular exponentiation. At any simple prime p forced into n, every odd divisor of p+1 must divide n too. The checker therefore follows each chain of divisors to a contradiction. It checks primality only where the argument uses it.

A divisor of n coprime to 5 and 257 cannot be 2 modulo 3. Such a divisor would have a prime factor congruent to 2 modulo 3 other than 5 and 257. Its simple component would use the factor of 3 already supplied by 5+1. Other terminal contradictions use the forbidden primes in the statement, the exhausted valuations at 3, 5, 7 and 19 (the last is supplied by 607+1), or the product of the seven compulsory simple-prime abundancies. See the proof of the 607 implication in support.md.

As an example, 18,093,927,039,368,350,337 divides 256^41+1. It is 2 modulo 3 and coprime to 5·257. No primality assumption about this divisor is needed to rule out 41.

Factor candidates came from the Cunningham Project, main tables of 15 November 2026, Table 2+(4k), https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt . The factor tables serve only to find candidates. Run python check_cases.py, python check_odd_exclusions.py and python check_cunningham.py in this directory for the full exact verification. Pocklington witnesses for larger intermediate primes are included. No network or third-party package is needed.
