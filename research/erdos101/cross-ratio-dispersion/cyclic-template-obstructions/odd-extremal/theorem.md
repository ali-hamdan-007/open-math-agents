# Equality for an odd number of anchors

Let k=2h+1 and m=h²+1, with h≥2. Assume A⊂Z/m has at least two unordered representations of every residue by distinct anchors. Up to translation, A is symmetric about 0, contains 0 and has h pairs at zero and exactly two pairs at every nonzero target. Conversely this last condition gives an extremal basis. If h is odd (k≡3 mod 4), 4h−3 must be an odd square. If h is even (k≡1 mod 4), the modulus is odd.

Proof. Write e(t)=r(t)-2, b(t)=#{a∈A:2a=t}, S=sum e=h−2, g(x)=(x−4)(x−5), and J for the number of antipodal pairs when m is even, zero otherwise. The sum/difference energy identity is

    sum e(t)(4e(t)+4b(t)-2) = (k−4)(k−5) − 2J + sum_{u≠0} g(d(u)).

Here d(u) counts ordered differences. This follows by equating the sums of squares of d(u) and 4+2e(t)+b(t), expanding with sum b=k, sum b²=k+2J, d(0)=k and sum d=k². The disjointness inequality 2(e+2)+b≤2h+1 and b≤2 give e+b≤h−1. The largest possible multiplier is therefore 4h−6, and S(4h−6)=(k−4)(k−5). At odd order every g is nonnegative and J=0, forcing e+b=h−1 wherever e>0. As b≤1, a positive term must use all S and have b=1. Its h pairs and its fixed point exhaust A. When h=2 the set is the entire group and has the claimed structure directly.

At even order the midpoint summand obeys g(2J)−2J≥−4. Consequently sum e(h−1−e−b)≤1. For h≥7, some positive term must have zero defect since S=h−2>1. With S=h−2, a zero-defect term must have (e,b)=(S,1) or (S−1,2). In the latter case the leftover term e=1 has defect at least h−4>1. Thus (S,1) occurs, again giving full reflection. Translate the unique included fixed point to zero. All nonzero targets have zero excess.

For h=5 the extra pattern (e,b)=(2,2) and (1,2) is permitted by the defect bound. Both targets are even. The alternative single saturated target is also even. Hence all odd targets have exactly two representations, so the parity class sizes sum to 11 and multiply to 26, impossible. For h=3 a direct enumeration of all 120 seven-element subsets of Z/10 finds 20 bases, each with three representations and one diagonal at its unique excess target (test.py). Thus the asserted centering holds for all h≥2.

At even order let x be the number of even anchors minus the number of odd anchors after centering. Evaluating the ordered sum counts at the parity character gives x²=k+2(h−2)=4h−3. This is an arithmetic obstruction independent of any odd-prime quotient.

## Uniform odd-prime obstruction in both parity classes

For every odd prime p dividing m let l be the least positive exponent with 2^l≡±1 (mod p). If (2k)^l≢1 (mod p), there must be an integer z satisfying

    z²−z=2h−4,   z≡k (mod p).

Moreover the quotient of the centered set has multiplicity (k+(p−1)z)/p at zero and (k−z)/p on every other residue. These quantities must lie between zero and m/p.

Indeed let ζ be a primitive p-th root, x=sum_{a∈A} ζ^a, and f(T)=T²−2h+4. Symmetry makes x real; evaluating the ordered sum counts gives σ₂(x)=f(x) where σ₂ acts on ζ by squaring. This uses only the invertibility of 2 modulo p, including when m is even. Therefore f^l(x)=x. Every conjugate y has the same property and all conjugates reduce to k under ζ↦1 modulo p. Since f(k)−k=4m, if x≠y then cancellation in the iterated differences yields

    1 = product_{0≤i<l}(f^i(x)+f^i(y)) ≡ (2k)^l (mod p),

a contradiction. Thus x=z is a rational algebraic integer and f(z)=z. Fourier inversion on Z/p gives the multiplicities. In particular 8h−15=(2z−1)² is necessary when the derivative condition holds.

## Explicit infinite exclusions

Whenever h≡13 (mod 17) and h≡1 (mod 3), the modulus h²+1 is impossible. Here 17 divides m, l=4, 2k≡3 (mod 17) and 3⁴≡13≠1. But 8h−15≡2 (mod 3) is not square. This supplies an arithmetic progression in each parity class (together h≡13 mod 51).

In particular, for every integer j≥0, take v=41+510j, h=(v²+3)/4. Then h is odd, h≡13 (mod 17), h≡1 (mod 3), 4h−3=v², and h≡1 (mod 5). Thus the order is even and passes the order-two test. It has no quotient of order five, yet the order-17 obstruction excludes it. The first example has k=843 and m=177242. The argument concerns equality at order h²+1 and does not exclude smaller orders.
