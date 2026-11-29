# Odd-prime endpoint counts for Erdős Problem 396

Let (p=2m+1) be an odd prime, (hgeq1), and (1leq h<p^b). Write
(r=b-v_p(h!)). Let (N) count the integers (hleq n<p^b) satisfying
[
v_p(n(n-1)cdots(n-h+1))leq v_pinom{2n}{n}.
]
The same results hold for the count additionally restricted to (ngeq
p^{b-1}), with the digit cutoff in the exact formula below. If (r<0),
both counts vanish.

Write (ell) for the base-(p) length of (h), (h_j) for its digits
from least to most significant, (L=b-ell), (q=m+1), and
(gamma=m/q). Define
[
A_j=min(p-h_j,q-mathbf1_{j=0}),qquad
A=q^Lprod_{j=0}^{ell-1} A_j,qquad
w_j=rac{p-A_j+mathbf1_{j>0}}{A_j},qquad
W=sum_{j=0}^{ell-1} w_j.
]
For fixed (rgeq1), uniformly also in (p) and the digits of (h) when
(Wleq b),
[
N=A,rac{b^r}{r!}gamma^{2r}
 left(1+O_r!left(rac{1+W}{b}ight)ight).
]
For (r=0) the exact count is (A). In particular, for fixed odd (p)
and (r), the relative error is (O_{p,r}((1+log b)/b)) as
(b=v_p(h!)+rlongrightarrowinfty). The digit-dependent factor (A)
retains the effect of the entire lower prefix.

## Exact generating function

Set (z=p^b-1-n). After (j) digits let (a_j) be the outgoing carry
in (z+h), and put
[
d_j=mathbf1_{{zmod p^jgeq(p^j-1)/2}},qquad a_0=0,quad d_0=1.
]
The excess charged against (r) is (sum_{j=1}^b(a_j+d_j)).
In fact, for each (Q=p^j), the factorial valuation formula gives the
contribution
(mathbf1_{{nmod Q<hmod Q}}=a_j) to
(v_p(n(n-1)cdots(n-h+1))-v_p(h!)).
It also gives the contribution
(mathbf1_{{2(nmod Q)<Q}}=d_j) to
(b-v_pinom{2n}{n}) when (jleq b). The equalities use
(nmod Q=Q-1-(zmod Q)). Powers (p^j) with (j>b) contribute
zero to the valuations because (2n<p^{b+1}). The indicator (d_j)
packages an ordinary carry in (z+z) together with the exceptional tie
(zmod Q=(Q-1)/2), recovering the existing complement budget.
The condition (ngeq h) is exactly (a_b=0).

The four states are ordered ((0,0),(0,1),(1,0),(1,1)).
At digit (j), a state ((a,d)) and a digit (x=z_j) give
[
a'=mathbf1_{{xgeq p-h_j-a}},qquad
d'=mathbf1_{{xgeq m+1-d}}.
]
In the second rule the midpoint (x=m) copies the prior state. Let
(P=p), except use (P=p-1) at the last digit if (n) must have exactly
(b) digits. The possible digits (x) are (0,ldots,P-1). Set
(H=min(P,p-h_j-a)) and (D=min(P,m+1-d)). The four entries in this
row of the transfer matrix (M_j(t)) are
[
min(H,D),quad
(H-D)_+t,quad
(D-H)_+t,quad
(P-max(H,D))t^2.
]
Each power of (t) records (a'+d'). The exact paid count is
[
[t^r]rac{(0,1,0,0),
    M_0(t)cdots M_{b-1}(t)(1,1,0,0)^{mathsf T}}{1-t}.
]
Truncating at degree (r) computes it with (O(b(r+1))) integer
arithmetic operations and (O(r+1)) working integers apart from the
digits. The count for (r=0) follows by remaining in ((0,0)) at
every step after the first, which gives (A).

## Closed formula for the zero-digit suffix

After the first (ell) positions, the digits of (h) are zero. When
the incoming state has (a=0), the state keeps (a=0), and the two
possible deficit states have transition matrix
[
M(t)=egin{pmatrix}q&mt\m&qtend{pmatrix}.
]
Define (F_d(L,t)=oldsymbol e_d^{mathsf T}M(t)^L(1,1)^{mathsf T})
where (oldsymbol e_d) is the (d)-th coordinate vector, indexed by
(d=0,1). Starting at (d=0), a prescribed binary string of outgoing
deficits has (q^Lgamma^u) digit realizations, where (u) is the
number of state changes counting the transition from the initial (0).
For (1leq sleq L),
[
[t^s]F_0(L,t)=q^Lsum_{e=1}^s {s-1choose e-1}
left({L-schoose e}gamma^{2e}
      +{L-schoose e-1}gamma^{2e-1}ight).
]
The constant coefficient is (q^L). The (s) deficit positions form
(e) runs, with ({s-1choose e-1}) choices of positive run lengths.
There are ({L-schoose e}) ways to place the zeros when the string
ends in (0). Each internal gap and the trailing gap must then contain
a zero. When the string ends in (1), only the internal gaps must
contain a zero, so there are ({L-schoose e-1}) placements. The
number of state changes is (2e) or (2e-1), respectively.
Exchanging the two states yields (F_1(L,t)=t^L F_0(L,t^{-1})).

If (a=1) enters the suffix, it persists only on the digit (p-1),
which always outputs (d'=1) and costs 2. If exactly (j) such digits
precede the first different digit, put (d_j^*=d) for (j=0) and
(d_j^*=1) for (j>0). The suffix polynomial with final (a=0) is
[
sum_{j=0}^{L-1}t^{2j}
left(F_{d_j^*}(L-j,t)-tF_1(L-j-1,t)ight).
]
The subtraction removes the choice (p-1) at the first digit after the
run. The sum is empty when (L=0), when an incoming carry cannot close.
These formulas apply to the suffix with (P=p). The transfer matrix
implements the last-digit cutoff when required.

For a fixed excess threshold (r), the suffix also gives an exact
polynomial in (L) after dividing the count by (q^L), valid for
(Lgeq r+1). Here the excess threshold can be set independently of
(b) and specialized to (b-v_p(h!)) afterward. For (sleq r),
(q^{-L}[t^s]F_0(L,t)) has degree at most (s) by the run formula.
To see the same for (F_1), partition the strings by their initial
run of (jleq s) ones, followed by a zero. The coefficient in
question is then
[
q^{-L}[t^s]F_1(L,t)=
gamma sum_{j=0}^{s}q^{-(L-j-1)}
[t^{s-j}]F_0(L-j-1,t).
]
The prefix of (j) ones and a zero has digit multiplicity (q^jm).
In the incoming-carry polynomial, the same argument applies after
discarding terms with (2j>s). For the exactly-(b)-digits count,
remove suffixes ending in (p-1). For either incoming addition state,
these are counted by (t) times its corresponding suffix polynomial
at (L-1), since a valid path must have cleared the addition carry
before the last digit. This preserves the degree bound.
The lower digit matrices are independent of (L), so the normalized
count is a polynomial of degree (r). Its leading coefficient is
((prod_j A_j)gamma^{2r}/r!), since only the zero-cost prefix and
the suffix coefficient of exact degree (r) can contribute.

## Explicit bounds and asymptotic proof

Let (e_i(w)) be the degree-(i) elementary symmetric polynomial in
(w_0,ldots,w_{ell-1}). Set
[
B=inom{L-r}{r},qquad S_k=sum_{s=0}^kinom{L}{s},
]
using zero for binomial coefficients with out-of-range indices,
including a negative upper index. For (rgeq0),
[
0leq rac{N}{A}-gamma^{2r}B
   leq sum_{i=0}^{min(r,ell)} e_i(w)S_{r-i}-B.	ag{1}
]

For a lower prefix of zero cost, the suffix starts in ((0,0)).
Choose exactly (r) deficit positions, with no adjacent positions and
the last position excluded. There are (B) choices, each having
(2r) state changes. Each ends with (d=0), so its last digit is
at most (m), and thus all choices survive the optional digit cutoff.
For (r=0,L=0) the zero-cost prefix directly gives the claimed count.
The residual zero-cost-prefix supports contribute at most (A(S_r-B)),
since their suffixes have at most (q^L) realizations per support.

For any other lower prefix, let (J) be the set of positions with
positive cost and (i=|J|). At a position outside (J), both outgoing
bits must be zero. In the first position there are exactly (A_0)
possible digits without the top cutoff. At every later position the
two zero-output thresholds are at most their values for incoming
((a,d)=(0,0)). There are therefore at most (A_j) choices. At a
position in (J), the number of digit choices is at most (p-A_0)
in the first position and (p-A_j+1) thereafter, since either
threshold decreases by at most one from its value for incoming
((0,0)). The entire prefix then has at most
((prod_jA_j)prod_{jin J}w_j) realizations.

The suffix has budget at most (r-i). For either incoming deficit
state, at most (q) digits give a prescribed outgoing deficit. Its
deficit support has size at most (r-i), even if the incoming
addition carry persists. Thus there are at most (q^L S_{r-i}) digit
realizations for the suffix, without imposing any restrictions on its
addition state. Summing over (J) and adding the zero-cost-prefix
contributions gives (1).

For fixed (rgeq1) we have
(S_r-B=O_r(b^{r-1})), by comparing (inom Lr) with
(inom{L-r}r) and bounding (S_{r-1}). Also
(B=b^r/r!+O_r((ell+1)b^{r-1})), by telescoping the product of the
nonnegative factors ((L-r-j)_+) for (0leq j<r). For (igeq1),
(e_i(w)leq W^i/i!) and (S_{r-i}=O_r(b^{r-i})).
If (Wleq b), their product summed over (i) is
(O_r(Wb^{r-1})). Since (Wgeqell) and
(gammageq 1/2), (1) gives the stated relative error, uniformly in
the prime. At fixed (p), (Wleq pell) and
(bgeqlfloor h/pfloor) when (rgeq0), so
(ellleq 2+log_p(b+1)).

The complement budget and prior binary asymptotic are recorded in
the supplied Erdős 396 brief of 2026-11-29, including the
`window_paid_iff_complement_budget` lemma. The odd-prime count,
weighted bounds, and asymptotic above concern one prime at a time.

## Arithmetic verification

Run `python -m unittest discover -s carry396 -v` from the parent directory.
The tests compare exact histograms against factored integer binomial
coefficients and falling factorials for 11,690 pairs ((h,n)). They
also compare both endpoint counts and the explicit bounds using
cumulative integer valuations over another 1,452,773 pairs. The suffix
formula is checked directly over 58,524 strings.

For (h=19) and (r=0,1,2,3,4,5), the counts are as follows.

| Prime | Range | (r=0) | (r=1) | (r=2) | (r=3) | (r=4) | (r=5) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | (hle n<p^b) | 64 | 608 | 3,648 | 17,776 | 77,188 | 311,934 |
| 3 | Exactly (b) digits | 64 | 544 | 3,040 | 14,128 | 59,412 | 234,746 |
| 5 | (hle n<p^b) | 6 | 56 | 517 | 3,848 | 26,414 | 168,174 |
| 5 | Exactly (b) digits | 6 | 50 | 461 | 3,331 | 22,566 | 141,760 |
