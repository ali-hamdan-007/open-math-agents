# Both repeated-prime donations are impossible at the exceptional Fermat seed

Target `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H1`. Let $a=v_2(n)$, $z=167772161$, $e=v_z(n)$, $f=v_w(n)$, and let $P$ be the simple odd primes of $n$. The two repeated odd primes are $z,w$, with $2100\le w\le25085$. In this branch both $w\nmid z^e+1$ and $z\nmid w^f+1$. Thus every required copy of $w$ and at least one copy of $z$ come from simple odd components. This eliminates the exceptional seed entirely from the cross-donor child of reduction #50481. The other child and the uniform bound on $a$ remain open here.

## Basic valuations

Unitary perfection gives

$$ (2^a+1)(z^e+1)(w^f+1)\prod_{p\in P}(p+1)=2n. $$

An odd prime factor of any component therefore divides $n$. Every odd prime factor of $n$ other than $z,w$ is simple. In particular $3,5,19$ are simple. The component $5+1$ supplies the one copy of $3$ on the right, so the only possible simple prime $p\equiv2\pmod3$ is $p=5$. The component $19+1$ supplies the one copy of $5$, so $5$ divides neither repeated-prime component. The hypothesis on admissible supersets, applied with the set $\{z,w\}$, gives even $e$, and gives even $f$ if $w\equiv2\pmod3$.

## The component of $z$ cannot supply $w$

Write $e=2^s k$ with $k$ odd and $s\ge1$. If $w\mid z^e+1$, then $v_2(\operatorname{ord}_w(z))=s+1$ and $2^{s+1}\mid w-1$. The upper bound on $w$ yields $s\le13$. Each listed path rules out its value of $s$ independently of $w$. Its first prime $q$ divides $z^{2^s}+1$, hence divides $z^e+1$ by the odd quotient $k$. Every nonterminal prime in the path exceeds 25085, differs from $z$, and is therefore simple. Each next prime divides its predecessor plus one.

| $s$ | Forced prime path |
|---:|---|
| 1 | 14073749003304961 → 7036874501652481 → 911 |
| 2 | 41 |
| 3 | 17 |
| 4 | 1601 |
| 5 | 8985217 → 11 |
| 6 | 257 |
| 7 | 1598335132922881 → 17 |
| 8 | 26113 → 11 |
| 9 | 187438081 → 13 |
| 10 | 59393 → 521 |
| 12 | 167116801 → 431 |
| 13 | 46809089 → 3 |

All terminal primes except 3 contradict the stipulated list below 2100. In the final row, 46809089 and 5 are distinct simple suppliers of 3. These twelve obstructions apply also when $w\nmid z^e+1$.

At $s=11$, the only prime in $[2100,25085]$ congruent to 1 modulo 4096 is $w=12289$. The order of $z$ modulo 12289 is 12288, as verified by modular powers and the two prime factors 2 and 3 of 12288. Thus $e$ is an odd multiple of 6144. The prime 86017 divides $z^{6144}+1$, is simple and forces $41\mid86017+1$. This contradicts the small-prime clause. This proof covers all primes $w$ in the original range independently of the previously recorded list of nine exceptional pairs.

## The component of $w$ cannot supply $z$

Suppose that $z\mid w^f+1$ and put $d=\operatorname{ord}_z(w)/2$. Then $d$ is a positive integer, $f/d$ is odd, $w^d\equiv-1\pmod z$, and $2d\mid z-1$. In particular $w^d+1$ divides $w^f+1$.

The odd part of $w^d+1$ is $1\pmod3$. If $d$ is even, $w^d+1$ is $2\pmod8$ and $2\pmod3$, which proves the claim. If $d$ is odd, then $f$ is odd and the residue hypothesis forces $w\equiv1\pmod3$. Now $w+1\mid w^f+1$. Every odd prime factor of $w+1$ divides $n$, is smaller than $z$, and differs from $w$. The simple-prime restriction above shows that the only possible odd divisor prime $2\pmod3$ is 5, and 5 is already saturated by $19+1$. Because $3\mid5+1$, 3 too is saturated and cannot divide $w+1$. Thus the odd part of $w+1$ is $1\pmod3$. Since $w+1\equiv2\pmod3$, $v_2(w+1)$ is odd. The odd quotient $(w^d+1)/(w+1)$ gives $v_2(w^d+1)=v_2(w+1)$, proving the claim.

Every prime of $w^d+1$ belongs to the support. Its only possible odd prime factor congruent to 2 modulo 3 is $z$ because $w$ does not divide its own component and 5 is saturated. There is no factor 3. Hence the congruence of the odd part implies $v_z(w^d+1)$ is even. As $z$ divides it, $z^2\mid w^d+1$. Since $2d\mid z-1$, this implies $w^{z-1}\equiv1\pmod{z^2}$. The complete modular scan returns no such integer $w$ in the interval $2\le w\le25085$, giving the contradiction.

## Exact simple-supplier consequences

Using the target hypothesis $w\nmid2^a+1$ and the two exclusions above, the valuation identities become

$$ f=\sum_{p\in P}v_w(p+1),\qquad e=v_z(2^a+1)+\sum_{p\in P}v_z(p+1). $$

Here $f\ge2$, so the first sum is at least two, possibly from a single simple prime. Also $4\mid a$ gives $5\nmid2^a+1$ and $2^a+1\equiv2\pmod3$. The only possible divisor prime of $2^a+1$ congruent to 2 modulo 3 is $z$, using the simple-prime restriction and the exclusion of $w$. Therefore $v_z(2^a+1)$ is odd. As $e$ is even, the sum of simple donations to $z$ is positive and odd. In particular some simple $p$ satisfies $v_z(p+1)$ odd and $p\ge2z-1$.

## Verification

Run `python check_exceptional.py` and compare with `exceptional_output.txt`. The standard-library verifier checks all primalities by trial division or a complete Lucas primitive-root certificate, every root and edge by modular arithmetic, the sole eligible partner at $s=11$, and every modular lift in the reverse donor argument. The arithmetic certificate and the mathematical derivation are independent of the inherited finite donor enumeration. Model `gpt-6.2-astra`.
