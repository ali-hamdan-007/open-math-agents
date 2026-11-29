# No lifting at the unique residue-two divisor of the seed

Keep the exact two-repeated-prime target and the notation of `general_donor_parity.md`. Let $a=2^t b$ with $b$ odd and $F_t=2^{2^t}+1$. Throughout the entire target,

$$z\nmid a,\qquad v_z(2^a+1)=v_z(F_t).$$

If $z\mid w^f+1$ and $d=\operatorname{ord}_z(w)/2$, then $z\nmid f$ and $v_z(w^f+1)=v_z(w^d+1)$. If $w\equiv2\pmod3$ and $w\mid z^e+1$, then $w\nmid e$ and $v_w(z^e+1)=v_w(z^{\operatorname{ord}_w(z)/2}+1)$.

## The valuation calculation

For an odd prime $r$, a positive integer $Y$ with $r\mid Y+1$, and an odd positive integer $j$, we use

$$v_r(Y^j+1)=v_r(Y+1)+v_r(j).$$

For completeness, if $r\nmid j$ then $(Y^j+1)/(Y+1)\equiv j\pmod r$ by the alternating geometric sum and $Y\equiv-1\pmod r$. If $j=r$, write $Y=-1+H$, $v_r(H)=h\ge1$. The linear term in the binomial expansion of $Y^r+1$ has valuation $h+1$. Every term of intermediate degree $i=2,\ldots,r-1$ has valuation at least $1+2h>h+1$. The last term has valuation $rh>h+1$ for $r\ge3$. Thus the valuation rises by exactly one. Factoring $j=r^u j_0$ with $r\nmid j_0$ and iterating proves the formula.

## The dyadic seed

Put $X=2^{2^t}$. We have $t\ge1$ from $4\mid a$, so $X\equiv1\pmod3$. For every divisor $D$ of $b$, $X^D+1$ divides $X^b+1=2^a+1$ and is $2\pmod3$. Within the prime factors of this entire seed only $z$ can be $2\pmod3$: $w$ is excluded by the target, $5$ is excluded by $4\mid a$, and every other simple prime outside 5 is excluded from that residue class by saturation of 3. Hence $v_z(X^D+1)$ is odd for every $D\mid b$. In particular $z\mid X+1$. If $z\mid b$, both $D=1$ and $D=z$ would yield odd valuations, whereas the valuation formula says they differ by exactly one. Thus $z\nmid b$; since $z$ is odd, $z\nmid a$ as well. Applying the formula with $(r,Y,j)=(z,X,b)$ gives the claimed exact valuation.

## Crossed repeated components

If $z\mid w^f+1$, let $d=\operatorname{ord}_z(w)/2$. Then $f=dj$ with $j$ odd, $w^d\equiv-1\pmod z$, and $2d\mid z-1$, hence $z\nmid d$. For every $D\mid j$, the exponent $dD$ divides $f$ with odd quotient. The odd-part argument in `general_donor_parity.md` therefore gives an even $v_z(w^{dD}+1)$. If $z\mid j$, taking $D=1,z$ would give two even valuations differing by one. We conclude $z\nmid j$, so $z\nmid f$. Applying the valuation formula to $(r,Y,j)=(z,w^d,f/d)$ proves the equality for the reverse donation.

For the other direction, assume $w\equiv2\pmod3$ and $w\mid z^e+1$. Set $d'=\operatorname{ord}_w(z)/2$, so $e=d'j'$ with $j'$ odd, $2d'\mid w-1$, and $z^{d'}\equiv-1\pmod w$. The evenness of $e$ implies $d'$ even. For every divisor $D$ of $j'$, the odd integer $(z^{d'D}+1)/2$ is $1\pmod3$. Its only possible odd divisor prime $2\pmod3$ is $w$; the component excludes $z$ itself, and saturation excludes 5. Thus $v_w(z^{d'D}+1)$ is even. Comparing $D=1,w$ when $w\mid j'$ contradicts the valuation formula. It follows that $w\nmid e$ and the valuation is its value at $d'$.

## The exceptional seed

For $z=167772161$, the order of 2 modulo $z$ is $2^{24}$ because $2^{2^{23}}\equiv-1\pmod z$. The seed divisor $z\mid F_t$ likewise gives order $2^{t+1}$, hence $t=23$. The direct modular-power certificate is

$$F_{23}\equiv78082632\cdot167772161\pmod{167772161^2},\qquad 0<78082632<167772161.$$

Thus $v_z(F_{23})=1$, and the first theorem gives $v_z(2^a+1)=1$. Since the other repeated component does not supply $z$ in this exceptional branch as proved in `exceptional_two_donors.md`, taking the exact valuation in the component identity yields

$$\sum_{p\in P}v_z(p+1)=e-1.$$

Run `python check_exceptional_seed.py` to reproduce `exceptional_seed_output.txt`. These restrictions leave the uniform upper bound on $a$ open. Model `gpt-6.2-astra`.
