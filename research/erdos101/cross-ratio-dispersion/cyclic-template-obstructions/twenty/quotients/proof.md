# Quotient exclusion for parity split \(7+13\) in \(\mathbb Z/88\mathbb Z\)

Let \(A\subset\mathbb Z/88\mathbb Z\) have 20 elements and give at least
two unordered distinct-anchor representations of every target.
Write \(r(t)\) for this count, \(e(t)=r(t)-2\), \(b(t)\) for the number of
anchors satisfying \(2a=t\), \(d(u)=|A\cap(A+u)|\), and \(J\) for the
number of unordered antipodal anchor pairs. Suppose the parity split is
\(7+13\). Translation lets us take the smaller class to be even.
There are \(7\cdot13=91\) mixed pairs, so the odd excess is \(91-2\cdot44=3\).
The total excess is \(\binom{20}{2}-176=14\), and the even excess is 11.

## Modulo 22 projection

Index the even and odd anchor counts separately by residue modulo 11.
Write these vectors \(a,b\). They have respective sums 7 and 13, and each
coordinate is at most 4 because it refines a residue modulo 22. Their
cyclic convolution records the projected odd representations. Each odd
quotient target has four odd lifts modulo 88, so
\[
(a*b)_i=8+\nu_i,
\]
where \(\nu\) is the multiplicity vector of the three odd excess units
projected modulo 11. Multiplication by an odd unit modulo 88 and
translation by an even residue act as all affine transformations
modulo 11 on the target residues while preserving minority parity.
Each nonzero multiplier mod 11 can lift to an odd unit, and \(2c\)
for even \(c\) runs through all residues mod 11.

There are four affine orbits of multisets of size three, represented by
\[
(0,0,0),\quad(0,0,1),\quad(0,1,2),\quad(0,1,3).
\]
The verifier confirms these via the minimum image under the 110 affine
maps, over all \(\binom{13}{3}=286\) multisets. It enumerates \(a\) only.
Over \(\mathbb F_{67}\), the element 9 has order 11, and the cyclic
transform is invertible by root-of-unity orthogonality. The spectra of
all four right sides are nonzero at every frequency. Hence any zero
in the spectrum of \(a\) rules it out, and otherwise the spectrum of
\(b\) is uniquely fixed by division. Each coefficient of \(b\) lies in
\([0,4]\), so the modular solution can produce at most one integer
vector \(b\). The verifier checks the bounds, sum, and exact convolution.

Interleave \(a,b\) into counts \(n_i\) indexed modulo 22 by giving each
index the count of the corresponding parity and residue modulo 11.
For each target \(t\bmod22\), its projected restricted pair count
\(S_t\) sums \(n_in_j\) for \(i<j\) with \(i+j=t\) and
\(\binom{n_i}{2}\) for \(2i=t\). Each \(S_t\) must be at least 8.

| Orbit | Minority vectors | Nonzero spectrum | Exact bounded convolution | All \(S_t\ge 8\) |
|---|---:|---:|---:|---:|
| 000 | 18,722 | 16,082 | 0 | 0 |
| 001 | 18,722 | 16,082 | 66 | 1 |
| 012 | 18,722 | 16,082 | 99 | 33 |
| 013 | 18,722 | 16,082 | 143 | 17 |

The three profiles with two \((e,b)=(4,2)\) even centers and largest
covered reflection 14 have odd excess three concentrated at one target.
They all lie in orbit 000 and are excluded here.

## Difference energy eliminates the other 51 vectors

Set \(g(x)=(x-4)(x-5)\). Ordered sum representations are
\(R(t)=4+2e(t)+b(t)\). Collisions in ordered sums and ordered
differences count the same additive energy, so
\(\sum_tR(t)^2=\sum_ud(u)^2\).
We have \(\sum b(t)=20\), \(\sum b(t)^2=20+2J\), \(d(44)=2J\),
and \(\sum_{u\ne0}d(u)=380\). Expanding gives
\[
B=\sum_t e(t)(4e(t)+4b(t)-2)-240+2J-g(2J)
=\sum_{u\notin\{0,44\}}g(d(u)).
\]

For quotient counts \(n_i\), let \(D_k=\sum_i n_i n_{i-k}\).
This sums \(d(u)\) over the four lags lifting \(k\bmod22\).
Define \(H(s,m)\) as the minimum of \(\sum_{i=1}^m g(x_i)\)
over nonnegative integers summing to \(s\). Discrete convexity makes
the minimum occur at integers differing by at most one. Pairing
opposite lags, a necessary lower bound on \(B\) is
\[
2g((D_0-20-2J)/2)+2H(D_{11}/2,2)
 +2\sum_{k=1}^{10}H(D_k,4).
\]
For the first term use \(d(0)=20,d(44)=2J,d(22)=d(66)\).
For the second, the four lags are two opposite pairs.
For the third, the four lifts of each \(k\) pair with those
of \(22-k\). The two halved arguments must be nonnegative integers.

In each fiber of size \(n_i\), the antipodal pairing has two disjoint
pairs, of which at least \(\max(0,n_i-2)\) and at most
\(\lfloor n_i/2\rfloor\) can be full. Summing yields a range for \(J\).
Each even excess center with \(b(t)=2\) consumes one full antipodal pair.
If such a center projects to \(k\), the pair lies in some fiber \(i\)
with \(2i=k\), giving capacity \(\sum_{2i=k}\lfloor n_i/2\rfloor\)
for these centers. The total diagonal capacity at an even \(k\) is
\(\sum_{2i=k}n_i\), and its projected excess budget is \(S_k-8\).

The verifier enumerates every odd partition of 3 and even partition of
11 with its possible diagonal counts. An odd partition with fewer
parts than the number of projected odd centers is impossible. If the
counts of parts and projected centers agree, the parts must match the
projected multiplicities. The verifier lets extra odd parts collide
freely, an allowable relaxation. At even centers it permits every
\(b\in\{0,1,2\}\) with \(4+2e+b\le20\).
It enumerates possible \(J\), applies the lower bound for \(B\), and
places each even part \((e,b)\) in any allowed quotient class. Each
placement consumes its excess and diagonal budgets, plus one antipodal
slot if \(b=2\). No placement remains across all 51 inputs. This rules
out the entire \(7+13\) split independently of the prior enumeration
of energy profiles and without a lift search modulo 88.

## Independent modulo 8 check for the three specified profiles

A parity-preserving affine change places the odd excess center at
\(1\bmod8\), since translations by even anchors add 0 or 4 and
negation swaps the classes 1 and 3 modulo 4. Index anchor residues
as \(2i\) and \(2i+1\), \(i\bmod4\). Their mixed convolution must be
\((25,22,22,22)\). Exhaustively enumerating count totals 7 and 13 gives
16 pairs of vectors, of which 12 have the required even quotient
coverage. The even profiles with excess partition \(3+4+4\) fit none
of those 12. The partition \(1+2+4+4\) fits four vectors, but in each
the class in which \(1\) and \(4\) must coincide has diagonal capacity
three. Both centers have \(b=2\), requiring four. This excludes all
three specified profiles independently of the modulo 22 calculation.

Run python3 mod8.py and python3 refine22.py from this directory.
