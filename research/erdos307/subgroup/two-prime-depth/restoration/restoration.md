# One more class restores the swaps modulo 57

Each of the 32 additional reduced residue classes restores a simultaneous swap at the starting squared product 1 and even side size. The added block can have length \(\operatorname{lcm}(57,\operatorname{ord}_{57}(r),2)\) for residue \(r\). This is 114 if \(r^2\bmod19\) is a power of \(8^2\), and 342 otherwise. These lengths are the least that make the block neutral in product, reciprocal sum, and parity. If only product and reciprocal sum are required to be neutral, \(\operatorname{lcm}(57,\operatorname{ord}_{57}(r))\) also suffices, since the selected side uses at most six new primes.

The base support contains \(68+114t\) primes in class 46 and positive multiples of 114 in each of 26, 49, and 50. The starting side has six primes in class 46. Put \(j(r)=\log_4(r^2\bmod19)\) in \(\mathbb Z/9\mathbb Z\) and write a subset state as \((j,\varepsilon,U)\), where \(\varepsilon\) is its size parity and \(U\) is its reciprocal sum modulo 57. Every unit square is 1 modulo 3, so \(j\) determines the squared product modulo 57. The padded support has product \(N\equiv7\) and cofactor sum \(C\equiv50\pmod{57}\) and adding a neutral block keeps both values. Thus the required target is \((0,0,7)\). At that target the first swap holds since \(U=N/A^2=N\), and the second follows from \(1+N^2=C\).

Using capacities \((68,114,114,114)\) in classes \((46,26,49,50)\), the checker enumerates exactly the 114 old states
\[
\{(j,\varepsilon,U): j\in\{0,3,6\},\ \varepsilon\in\mathbb Z/2\mathbb Z,\ U\in\mathbb Z/57\mathbb Z,\ U\equiv j/3\bmod3\}.
\]
Starting from the zero state, for each class it adds every allowed number of copies of \((j(r),1,r^{-1})\), retaining one witness per state. Greater base populations cannot enlarge this state set because all four old classes satisfy the same relation.

Write \(j=j(r)\), \(u=r^{-1}\bmod3\), and let \(k\) be the count selected from the new class. The required old state has square logarithm \(-kj\bmod9\), parity \(-k\bmod2\), and reciprocal sum \(7-kr^{-1}\bmod57\). It is reachable exactly when \(kj\equiv0\pmod3\) and \(1-ku\equiv-kj/3\pmod3\).

- If \(3\mid j\), being outside the old four classes gives \(u-j/3\ne0\pmod3\). The least positive choice is the representative 1 or 2 of \((u-j/3)^{-1}\pmod3\).
- If \(3\nmid j\), set \(k=3h\). The least positive choice of \(h\) is the representative 1 or 2 of \((-j)^{-1}\pmod3\), giving \(k=3\) or 6.

The table gives one witness for each class. Every witness uses at most four primes from class 46, six from 26, four from 49, and four from 50. Those counts suffice for the selected side, while the stipulated padded populations ensure that its complement also has at least three primes. The table's extra prime counts are exact minima for the fixed starting target. The checker verifies the two swap equations directly, as well as squared product and parity.

| Extra class | Neutral block | Extra selected | Counts in 46, 26, 49, 50 |
| ---: | ---: | ---: | :--- |
| 1 | 114 | 1 | (1, 0, 0, 4) |
| 2 | 342 | 6 | (1, 2, 0, 1) |
| 4 | 342 | 3 | (1, 1, 1, 0) |
| 5 | 342 | 6 | (0, 3, 1, 0) |
| 7 | 114 | 2 | (2, 1, 1, 0) |
| 8 | 114 | 1 | (1, 3, 1, 0) |
| 10 | 342 | 3 | (3, 2, 0, 0) |
| 11 | 114 | 1 | (0, 0, 2, 3) |
| 13 | 342 | 3 | (0, 5, 0, 0) |
| 14 | 342 | 6 | (0, 0, 1, 3) |
| 16 | 342 | 6 | (0, 0, 4, 0) |
| 17 | 342 | 6 | (4, 0, 0, 0) |
| 20 | 114 | 2 | (2, 1, 0, 1) |
| 22 | 342 | 6 | (3, 0, 1, 0) |
| 23 | 342 | 3 | (1, 1, 1, 0) |
| 25 | 342 | 3 | (2, 1, 0, 0) |
| 28 | 342 | 3 | (2, 0, 0, 1) |
| 29 | 342 | 3 | (3, 2, 0, 0) |
| 31 | 114 | 2 | (0, 0, 3, 1) |
| 32 | 342 | 3 | (0, 5, 0, 0) |
| 34 | 342 | 3 | (0, 0, 2, 1) |
| 35 | 342 | 6 | (0, 0, 4, 0) |
| 37 | 114 | 1 | (0, 1, 0, 2) |
| 40 | 342 | 6 | (1, 2, 0, 1) |
| 41 | 342 | 6 | (3, 0, 1, 0) |
| 43 | 342 | 6 | (0, 3, 1, 0) |
| 44 | 342 | 3 | (2, 1, 0, 0) |
| 47 | 342 | 3 | (2, 0, 0, 1) |
| 52 | 342 | 6 | (0, 0, 1, 3) |
| 53 | 342 | 3 | (0, 0, 2, 1) |
| 55 | 342 | 6 | (4, 0, 0, 0) |
| 56 | 114 | 2 | (0, 6, 0, 0) |

Run `python verify.py` to reproduce and check the table.

## General padding consequence

Let \(p<q\) be odd primes and \(m=(q-1)/2\). At fixed \(e<v_p(m)\) and \(c\ne0\bmod p\), take all unit classes with \(p^e\mid j(r)\) and \(r^{-1}\equiv c\,j(r)/p^e\pmod p\), where \(j(r)\) is the discrete logarithm of its square in the \(q\)-square group. Adding any other unit class eliminates the subgroup obstruction. If the new class has a logarithm of lower \(p\)-adic valuation, every map compatible with the expanded product projection is zero on the old projection, whereas the old reciprocal values are nonzero modulo \(p\). If it has a logarithm divisible by \(p^e\), the old classes force the same coefficient \(c\), and the new class violates that relation. The vertical kernel therefore surjects onto \(\mathbb F_p\). It already surjects onto \(\mathbb F_q\), since \(q\) does not divide the product-and-parity group order. A subgroup of the additive group modulo \(pq\) that surjects onto both components equals the full group.

For a finite support in these classes, let \(d_r\) be the order of the atom \((r^2,1,r^{-1})\) in the squared-product, parity, and reciprocal-sum group. If at least \(d_r-1\) primes remain unfixed in each class, every subgroup element is attained using unfixed primes by reducing each generator coefficient modulo \(d_r\). The unfixed part of a starting quadratic split supplies an attainable squared-product and parity coordinate. The full vertical kernel lets that coordinate carry any reciprocal sum. Subtract the reciprocal sum of the fixed primes on the first side from the desired total \(N/A^2\) and use the resulting unfixed target. Adding the fixed primes back preserves their placements, the starting squared product, and parity, and realizes both swaps. Any prescribed finite number of fixed placements can be accommodated by padding each class with multiples of \(\operatorname{lcm}(pq,\operatorname{ord}_{pq}(r),2)\), which preserves the starting quadratic split when the padding goes to its complement.

The same conclusion holds with the exact side product fixed. The map from the attainable exact-product and parity group to its squared-product and parity image has kernel of order dividing four. Every homomorphism from the first group to either odd prime additive group annihilates this kernel. Thus a missing reciprocal coordinate would already have given an obstruction at the squared-product level. The independently written `independent.py` exhibits all 32 cases at modulus 57 using only the original 68 primes of class 46 and one outside block; other neutral padding may stay on the complementary side.
