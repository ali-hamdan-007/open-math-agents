# Opposite carry behavior at the two linear cyclotomic factors

Fix a window width $h\ge1$, and take $1\le j\le h$ and integers $B\ge2$, $d\ge1$ with $n=jB^d-1\ge h$. Then $n-(j-1)=j(B^d-1)$ is one window term. The cyclotomic factorization of this term always contains $\Phi_1(B)=B-1$, and it contains $\Phi_2(B)=B+1$ when $d$ is even.

## The predecessor factor

Suppose $B-1=cp^a$ for a prime $p$ and integers $a,c\ge1$, and that
$$
p>2j(1+c)^d.
$$
Then $p$ is unpaid. In fact, substituting $B=1+cp^a$ gives
$$
n=(j-1)+\sum_{k=1}^d j\binom dk c^k p^{ak}.
$$
Each coefficient is nonnegative and is strictly less than $p/2$, since it is bounded by $j(1+c)^d$. The terms occupy distinct base-$p$ positions, so these coefficients and the intervening zeros are the base-$p$ digits of $n$. Doubling produces no carries. Consequently $v_p\binom{2n}{n}=0$, while $p$ divides the window term $j(B^d-1)$.

If the entire window is paid, take any $p^a\parallel B-1$ and put $c=(B-1)/p^a$. Necessarily
$$
p\le 2j(1+c)^d\le 2^{d+1}j\,c^d,
\qquad
p^{ad+1}\le 2^{d+1}j(B-1)^d .
$$
In particular, for $B>2$,
$$
P^+(B-1)\le (2^{d+1}j)^{1/(d+1)}(B-1)^{d/(d+1)}.
$$
Thus any strategy that requires all cyclotomic factors of this term to be prime fails whenever $B-1>2^{d+1}j$. This applies even if the other factors have favorable carry behavior. For fixed $d$ and $j$, it gives the necessary bound $P^+(B-1)\ll_{d,j} n^{1/(d+1)}$. Measured in terms of $B-1$, the exponent $d/(d+1)$ approaches one as $d$ increases.

## The successor factor

Suppose $d$ is even, $B+1=cp^a$ with $a,c\ge1$, and
$$
p>\max(2h,2jd c).
$$
Then $p$ is paid for the whole window. Since $p\nmid cjd$ and $B=-1+cp^a$, the binomial expansion gives
$$
B^d-1=(1-cp^a)^d-1\equiv -dc\,p^a\pmod{p^{2a}},
\qquad v_p\bigl(j(B^d-1)\bigr)=a .
$$
No other term contributes because $p>h$. Set $K=jd c$. For every level $s=a+1,\ldots,2a$, the least nonnegative residue of $n$ modulo $p^s$ is
$$
p^s-Kp^a+j-1.
$$
Indeed this lies in $[0,p^s)$ since $1\le K<p/2$ and $j-1<Kp^a$. It exceeds $p^s/2$ because $Kp^a<p^{a+1}/2\le p^s/2$. Thus each of these $a$ levels contributes a carry, paying the full demand at $p$. In particular a prime successor $B+1>\max(2h,2jd)$ is paid when $d$ is even. For a general successor factorization, the inequality $p>2jd c$ is equivalent to $p^{a+1}>2jd(B+1)$.

The two criteria are deterministic and apply to any representation $n=jB^d-1$, including each branch of the [fixed-degree construction](argument.md) and its growing-degree variant. They give no test for the other factors of a branch or for the whole window when neither size criterion holds.

## Exact finite checks

Run the accompanying Python script to reproduce the fixture table. It computes the window demand by integer division and the central-binomial supply independently by the Legendre formula and by direct doubling digits. In the successor fixtures it checks every claimed carry level.

A second [bounded enumeration](bounded-linear-check.py) covers every prime through 199, exponents 1 through 3, cofactors 1 through 4, degrees 1 through 6, and every offset at widths 1 through 5 satisfying the indicated inequalities. It verifies 17,085 predecessor cases and 17,553 successor cases.
