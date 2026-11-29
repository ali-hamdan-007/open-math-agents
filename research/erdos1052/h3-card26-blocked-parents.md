# Two parent exclusions on fixed-prefix simple chains

Extend the ordered-prefix bounds and source balances of [the size 24–25 argument](h3-card24-source-balance.md). In the fixed-denominator estimate, $q=19$ and $q=31$ are prospective simple leaves because the denominators $20$ and $32$ are always supported on 2 and 5 and have the correct residue. Their baseline fixed-chain allowances at prefixes where the respective root is outside $F$ are

$$A_{19}=1/19+1/37+1/73+2/582,\qquad A_{31}=1/31+1/61+2/486.$$

These equal the original maxima in the audited chain proof; each is less than the respective baseline $C_0/d$, which the exact replay checks. Suppose $37\in F$ and $19\notin F$. No simple chain can use $2\cdot19-1=37$ as a parent. Any remaining simple parent has the shape $(6j+2)19-1$ for $j\ge1$ and is at least 151. Thus $A_{19}$ can be replaced by $1/19+2/150$. Likewise, if $61\in F$ and $31\notin F$, the first parent $2\cdot31-1=61$ is unavailable and the next possible parent is at least 247, allowing replacement of $A_{31}$ by $1/31+2/246$. Empty tails are included in both bounds. Roots in $F$ already have zero allowance and receive no such deduction. The two allowances are at distinct denominators.

In the 5-adic capacity estimates an impossible simple root at 19 can still save $1/19$: after the new parent saving its remaining allowance is $1/19+2/150\ge1/19$. Thus the parent saving and the root saving use disjoint portions of the same allowance. The fixed denominator at 31 does not occur in the other source discounts. Subtract both applicable savings from the upper bound on $W$, and then run the same three $e_5$ cases and the same exhaustive search. This intervention only requires that the larger possible parents already be fixed as repeated primes. It applies to every infinite continuation of the region.

The [C++ checker](sieve/verify-h3-card26-blocked-parents.cpp) subtracts, in scaled integer units, $\lfloor2^{44}/37\rfloor+\lfloor2^{44}/73\rfloor+\lfloor2\cdot2^{44}/582\rfloor-\lceil2\cdot2^{44}/150\rceil$ at 19, and $\lfloor2^{44}/61\rfloor+\lfloor2\cdot2^{44}/486\rfloor-\lceil2\cdot2^{44}/246\rceil$ at 31. Both are lower bounds on the respective justified discounts. The previous size-26 obstruction now has exact branch ceilings $(1.920788209852,1.918778868702,1.921253820474)$. A separate exact-rational reconstruction checked each original chain allowance, the replacement caps, and the full replacement before exponentiation.

### Size 26

All 62,331,151 terminal regions for $|S|=26$ close. The maximum upper bound is $1.999999999990$. The worst region fixes $(7,11,17,19,23,29,41,53,71,73,79,103,113,127,137,167)$, leaving eight entries at least 179. Its unrounded rational case ceilings for $e_5=2,4,\ge6$ are $(1.999999999850,1.974146783331,1.965247952911)$. The C++ traversal was run with undefined-behavior sanitization; an independent reviewer reconstructed the tight region and checked the two parent deductions against the original chain allowances. Subject to the earlier size-25 exclusion, this gives $|S|\ge27$. The [saved output](sieve/h3-card26-blocked-parents.txt) identifies the extremal region.

Run from the [sieve directory](sieve/):

```sh
g++ -O3 -std=c++17 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all verify-h3-card26-blocked-parents.cpp -o /tmp/h3-blocked
/tmp/h3-blocked 26 > h3-card26-blocked-parents.txt
```

