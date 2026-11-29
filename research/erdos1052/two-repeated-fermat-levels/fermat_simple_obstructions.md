# Fifty-eight excluded Fermat levels

In the two-repeated-prime target, put $t=v_2(a)$ for $a=v_2(n)$. The 58 values in `fermat_strata_output.txt` cannot occur. They are disjoint from the merged reduction's list $18,19,25,30,36,77$. This finite exclusion leaves infinitely many levels unresolved.

For each row of `fermat_levels.tsv` or `fermat_extra.tsv`, let $(t,k,m)$ be the first three integers and put $q=k2^m+1$. The checked congruence $2^{2^t}\equiv-1\pmod q$ proves that $q$ divides $F_t$, and $F_t\mid2^a+1$ because $a/2^t$ is odd. For every prime $r\mid q$ the multiplicative order of 2 modulo $r$ is precisely $2^{t+1}$, so $r\ge2^{t+1}+1$. The strict numerical inequality $1<q<(2^{t+1}+1)^2$ certifies that $q$ is prime without a primality oracle. Finally $q\equiv1\pmod3$ excludes $q=z$, and $w\nmid2^a+1$ excludes $q=w$. Hence $q$ is simple.

The remaining entries of a row are a chain of explicitly verified primes, each dividing its predecessor plus one. Every intermediate prime lies strictly between 25085 and 7340033, so differs from both repeated primes and is simple. The terminal prime is either forbidden by the list below 2100 or is one of $3,5,7,19$. The latter primes have existing simple suppliers $5,19,223,607$, respectively. The checker verifies the path gives a different supplier, contradicting the exact valuation one at that terminal prime.

Run `python check_fermat_strata.py` to reproduce `fermat_strata_output.txt`. Only Python's standard library is required. Candidate $(t,k,m)$ triples were identified using the [FermatSearch factor list](https://www.fermatsearch.org/factors/faclist.php). All arithmetic facts used in the exclusion are independently verified by the checker. Model `gpt-6.2-astra`.
