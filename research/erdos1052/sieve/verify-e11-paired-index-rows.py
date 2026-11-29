"""Replay finite divisor exclusions for the exact paired-root H2 assumptions.

Each row gives t and ordinary primes dividing 2^(2^t-1)+1. When t|k the
odd number 2^t-1 divides the odd number a=2^k-1 with odd quotient.
Consequently these same primes divide the actual binary source 2^a+1.

The unitary balance is a product of the binary source, 3^11+1, and p+1
for each simple odd prime p dividing m, equal to 2m. The fixed primes
5,11 have been established upstream, and 19,31 are in the H2 hypotheses.
Every ordinary odd factor of any forced source therefore divides m once.
A repeated ordinary factor on the left contradicts simplicity. Otherwise
the two distinct large roots contribute at least two to the ternary
valuation of the left; all explicitly listed primes are smaller.
The binary source contributes at least one, and at least two when t is
even: 3 divides a then, giving 9 | 2^a+1 as a/3 is odd.
"""
from collections import Counter
from functools import lru_cache
from math import isqrt

ROWS = """
9 1753
11 179
25 334987
34 262147
35 17609
47 153443
51 150011
74 247531
86 43963
111 502643
113 20347
115 926963
123 187139
129 136067
146 13171
151 446969
155 173539
158 64489
161 2579
178 13963
185 290347
195 97961
201 16091
215 26723
221 7963
233 33577
237 37619
239 3833
249 2339
259 453137
263 520763
274 131641
285 331577
298 324497
305 538147
346 2083
359 34513
362 10867
371 5939
381 160091
397 57193
415 93187
422 65003
431 6899
461 44273
502 3019
519 155851
537 286483
545 427283
566 118931
586 158227
593 208739
622 384403
635 10163
669 256019
683 688969
687 109937
697 301123
719 448969
734 13219
743 321193
749 371513
753 7043
767 230107
779 12473
793 63443
806 12899
838 82139
839 53699
851 283 20963
877 70163
879 197009
895 22259
911 10939
933 671779
955 23747
985 709211
989 63299
993 238331
998 327347
1013 145897
1019 452443
1021 735139
1049 67139
1091 698249
1093 87443
1095 571579
1114 100291
1117 857873
1119 107473
1121 17939
1138 225347
1142 34267
1154 450067
1159 370883
1202 173137
1223 14683
1229 280219
1238 661099
1282 7699
1306 10457
1337 97283
1355 16267
1357 43427
1361 49003
1367 262489
1401 857419
1433 280883
1447 115763
1451 17419
1453 680083
1454 302459
1522 21323
1545 173209
1565 250403
1585 209227
1618 466009
1642 52553
1689 810737
1717 61819
1723 103387
1742 376297
1757 127763
1762 137443
1777 746411
1817 65419
1835 22027
1846 11083
1847 199483
1858 702379
1906 11443
1954 515923
1973 733963
1983 277691
""".strip()

@lru_cache(None)
def factors(n):
    primes = []
    for divisor in range(2, isqrt(n) + 1):
        while n % divisor == 0:
            primes.append(divisor)
            n //= divisor
    if n > 1:
        primes.append(n)
    return tuple(primes)


def verify(t, roots):
    assert t > 0 and len(set(roots)) == len(roots)
    for p in roots:
        assert p > 3 and factors(p) == (p,)
        assert pow(2, (1 << t) - 1, p) == p - 1

    incoming = Counter(factors(3**11 + 1)) + Counter(roots)
    forced = {5, 11, 19, 31} | {p for p in incoming if p > 3}
    checked = set()
    while forced - checked:
        p = min(forced - checked)
        assert 3 < p < 2**55 and factors(p) == (p,)
        successors = factors(p + 1)
        incoming.update(successors)
        forced.update(q for q in successors if q > 3)
        checked.add(p)

    if any(incoming[p] > 1 for p in forced):
        return "ordinary collision"
    binary_ternary_units = 1 + int(t % 2 == 0)
    paired_ternary_units = 2
    assert incoming[3] + binary_ternary_units + paired_ternary_units > 11, t
    return "ternary overflow"


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    checked = {}
    for row in ROWS.splitlines():
        t, *roots = map(int, row.split())
        assert t not in checked
        checked[t] = verify(t, roots)
    assert len(checked) == 134
    print(f"{len(checked)} index divisors verified")
    for reason, count in sorted(Counter(checked.values()).items()):
        print(f"{reason}: {count}")
