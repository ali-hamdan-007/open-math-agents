# Restoration with several primitive outside classes

Use the setting and padding assumptions of [the one-class result](restoration.md). Take \(e\ge1\), \(D=p^e\), and \(M=pD\). For an outside class \(r\) with \(p\nmid j(r)\), define its slope
\[
\lambda_r=D(r^{-1}\bmod p)-cj(r)\quad\bmod M .
\]
Fix an integer representative of the nonzero residue c throughout when labeling slopes modulo M. Every such slope is a unit. Every unit is attained: at fixed nonzero \(p\)-residue, the equation for \(\lambda_r\) specifies one exponent modulo \(M\), hence \(m/M\) exponents modulo \(m\) and two roots modulo \(q\) per exponent. Every unit slope has the same number \((p-1)(q-1)/M\) of corresponding classes.

For any fixed attainable product and parity of the old support, the required quotient target is \(T=D\delta\). The least selected outside count is the minimum number of available slopes summing to \(T\) modulo \(M\), with repetitions allowed up to their capacities. Indeed, the quotient map of the full state group is \((j,U)\mapsto D(U\bmod p)-cj\), and its kernel is the old attainable subgroup. The same quotient applies with exact product and parity fixed. Where a count bound \(k\) allows repetitions, it suffices that every listed slope have \(k\) available primes across all its classes. Old neutral padding supplies the old subgroup states, and padding with independently neutral blocks in the outside classes preserves the total product and cofactor sum.

## Density guarantees

Let \(S\) be the set of distinct available primitive slopes and suppose \(T\ne0\). One outside prime cannot suffice because \(T\) is divisible by \(p\). If \(|S|>\varphi(M)/2\), exactly two suffice. The reflection \(s\mapsto T-s\) preserves the unit set, so \(S\cap(T-S)\ne\varnothing\). It has no fixed unit, since \(2s=T\) implies \(p\mid s\). Thus these two primes can be taken from distinct slopes, and a single available prime of each slope suffices. If more than half of all primitive-log residue classes are available, the uniform fiber count implies more than half of all primitive slopes are available.

The strict half threshold is optimal. Choose one residue from each pair \(\{u,-u\}\) of nonzero residues modulo \(p\), and use all unit slopes reducing to a chosen residue. This gives exactly half the primitive slopes. No two of them sum to a multiple of \(p\), and hence no two restore any nonzero target. In this example, neutral padding in every represented outside class can supply arbitrary multiplicities.

For any nonempty \(S\), put \(A=\{0\}\cup S\) and \(k=\lceil(M-1)/|S|\rceil\). Let \(H\) be the stabilizer of the \(k\)-fold sumset \(kA\). If \(H\) is the whole group, \(kA\) is already the whole group. If \(H\) is proper, \(H\) consists of multiples of \(p\). The units in \(S\) therefore lie in cosets distinct from \(H\), and
\[
|A+H|-|H|\ge|S|.
\]
Kneser's addition theorem gives \(|kA|\ge k|A+H|-(k-1)|H|\ge k|S|+|H|\ge M\). Zero summands can be dropped. One neutral block per chosen slope gives sufficient capacity, since any block length is at least \(pq\) and \(k\le M-1\le m-1<pq\). Thus a fixed positive slope density \(\alpha=|S|/\varphi(M)\) gives a bound independent of depth, at most \(\lceil p/((p-1)\alpha)\rceil\). At density exactly one half, the bound is three, so the half-density construction above needs exactly three for every nonzero target.

## Growing lower bounds with several slopes in actual swaps

At \(p=3\), use the quadratic split family in [the one-class result](restoration.md). The two allowed squared-product branches have deficits \(1,2\), so their quotient targets are \(D,2D\). Choose two primitive slopes \(1,2\) and pad one outside class with each slope by neutral blocks. Both branches are obstructed without these classes. With \(S=\{1,2\}\), the exact minima for the two branches are \((D+1)/2,D\), respectively. For an integer sum of fewer terms, the maximum is below the least nonnegative representative of the target, so no congruence is possible. The first minimum is attained using one slope \(1\) and \((D-1)/2\) copies of slope \(2\), and the second is attained using \(D\) copies of slope \(2\). These representations can be completed to exact-product, even-parity swaps by the old subgroup argument. In any restored split the complement takes the other branch. Thus the total number of outside primes in a successful support of this type is at least \((3D+1)/2\), even though the construction uses larger neutral blocks.

More generally, for any \(2\le L<D\), make available all slopes \(s\in[1,L]\) with \(3\nmid s\), in one outside class per slope. For either branch \(T\in\{D,2D\}\), at least \(\lceil T/L\rceil\) selected outside primes are necessary. If \(L\) tends to infinity with \(L=o(D)\), the number of distinct available slopes and the restoration lower bound both tend to infinity. For comparison, with all primitive slopes or any fixed positive slope density, the selected count in a prescribed branch remains bounded.


For these interval sets, \(|S|=L-\lfloor L/3\rfloor\) and \(\varphi(3D)=2D\), so their density is asymptotic to \(L/(3D)\). The lower bound \(D/L\) therefore has order \(1/\alpha\). The density dependence of the general upper bound cannot be improved in order as \(\alpha\) tends to zero.

The accompanying verify_multi.py script reproduces finite sumset and swap checks. At \(q=19\) the two selected counts are \(2,3\). At \(q=109\) they are \(5,9\). The density checks enumerate all nonempty slope sets modulo \(9\) and check additional samples and the threshold examples modulo \(25,27,125\).
