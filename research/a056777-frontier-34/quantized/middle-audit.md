# Independent audit of the middle-root bounds

The normalized p,q equations have analytic solution H,J with H(0,0)=16 and J(0,0)=8. Deflate the monic moment cubic by the known root x=q+d. Its remaining factor is y²−(e₁−x)y+e₂−x(e₁−x). On setting y=Y/(u⁴v) and multiplying by u¹⁶v⁴, the result is a polynomial. Together with the two normalized root and remainder equations it has Jacobian at the origin in H,J,Y equal to

    16384  −49152       0
       32     −64       0
     4096       0   −4096

Thus the normalized middle root is analytic even at v=0, and y~p selects this branch. The separate coefficient-extraction script mid_indep.py uses this quadratic, producing W=Y−H+uJ/2+u²+vu⁴/2 with coefficients in ascending powers starting at u⁵:

    −3v/16, −9v/64, −29v/256, v(68v−49)/512, v(450v−169)/2048.

The remainder is O(u¹⁰) uniformly near (0,0). Direct substitution gives M=W/(v²u⁴)=K(y−p+(q+1)/2)+d², a multiple of four. For bounded w=Ku, M=−3w/16+O(wu+K²u⁶), hence M is strictly negative eventually, even for w→0. With fixed negative M, taking b=1/w, C=−3/(16M), one obtains b=C+3v/4+v²/(24C)−v³/(192C²)+O(v⁴) by substitution. The resulting quadratic rational approximation to integer d has nonzero error O(1/K) and fixed denominator, impossible. This proves divergence of q⁵/p⁴, also implied by the stronger proof below.

For bounded T=q¹¹/p⁹, q=o(p); the established K~q⁴/p³→∞ and u~2q/p imply K²u³~8T. Thus Ku²=O(K^(-1/3)) and v→0. Put m=−M and h=m/K. Then h=3u/16+9u²/64+29u³/256+49u⁴/512+o(u⁴). Indeed the omitted terms are O(vu⁴+u⁵+Ku⁶), each o(u⁴) without any lower bound on T. Direct multiplication and expansion give 1/u=3/(16h)+3/4+2h/9−4h²/27+o(h²), since h~3u/16 and error o(u⁴) in h affects 1/h by o(u²). Multiply by K and then by 9m. Consequently the integer N=27(K/4)²+27Km/4+2m²−9md satisfies N=4m³/(3K)+o(m³/K), valid even if m³/K→0. Since m>0 eventually, N>0 eventually and N~9T/128. The sign and small relative error rule out T→0.

Since 4|m and K/4 odd, N≡3 mod4. Modulo 9, N≡2m² lies in {0,2,5,8}. Their least simultaneous positive value is 11. Each finite limit of T lies in (128/9) times these admissible integers. In particular liminf T≥1408/9.
