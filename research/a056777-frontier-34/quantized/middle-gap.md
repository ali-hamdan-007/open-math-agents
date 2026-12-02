# The middle root excludes q=O(p⁴⁄⁵)

Along any sequence of remaining-orientation candidates with p→∞ one must have q⁵/p⁴→∞. Only the first estimates in uniform-gap.md are needed. Those estimates, including K→∞, hold whenever q=o(p). They use neither the second grid L nor the subsequent restriction on q⁹/p⁷.

Suppose q⁵/p⁴ remains bounded along a sequence. Then q=o(p). Write u=K/d, v=1/K, H=u⁴v p and J=u³v q as in uniform-gap.md, so (u,v,H,J)→(0,0,16,8) and w=Ku∼2q⁵/p⁴ is bounded. Write Y=u⁴v y. Since y∼p, Y→16. The cubic u²⁰v⁵F(Y/(u⁴v)) is a polynomial in u,v,H,J,Y, reducing at u=0,H=16,J=8 to −8192Y(Y−16). Its derivative in Y at Y=16 is nonzero. Consequently the simple middle root defines an analytic function Y(u,v) on the same implicit branch as H,J.

Put W=Y−H+uJ/2+u²+vu⁴/2 and define the integer M=K(y−p+(q+1)/2)+d². Exactly M=W/(v²u⁴). By coefficient comparison in the three polynomial equations, W has no terms below degree five in u; through degree eight its terms are

    −3vu⁵/16 − 9vu⁶/64 − 29vu⁷/256 + v(68v−49)u⁸/512.

Its u⁹ coefficient is v(450v−169)/2048. These calculations are verified by verify_middle.py. The remainder through degree nine is u¹⁰ times an analytic function near (0,0). After substituting u=wv, this gives the analytic expression

    M=−3w/16−9w²v/64−29w³v²/256−49w⁴v³/512+O(v⁴)

for bounded w. The remainder from terms of order u¹⁰ is O(w⁶v⁴). Thus M∼−3w/16 also for w→0. In particular M stays bounded and eventually negative. Pass to a subsequence with M fixed and negative. There w→−16M/3>0.

Write b=d/K²=1/w and C=−3/(16M). The last analytic expansion, now in b,v near C,0, has derivative 3/(16C²) in b at v=0. Solving it for b by implicit differentiation or coefficient comparison gives

    b=C+3v/4+v²/(24C)−v³/(192C²)+O(v⁴).

The coefficients may also be checked by substitution, as in the verifier. Multiplication by K² gives

    d=C K²+3K/4+1/(24C)−1/(192C²K)+O(K⁻²).

Since C is fixed rational, the quadratic polynomial in K has a fixed common denominator for all integer K. Its distance from the integer d tends to zero while remaining nonzero because C>0. This contradiction rules out every bounded subsequence of q⁵/p⁴.
