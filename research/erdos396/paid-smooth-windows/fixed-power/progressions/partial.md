# Simultaneously imposing paid prime powers in predecessor factors

Fix the width h and the degree data of the smooth-window family. Write
F(t) = A*t^D, n = F(t)-1 and B_j(t) = C_j*t^m_j, where m_j = D/d_j
and F = j*B_j^d_j. All coefficients, exponents and h are fixed positive
integers. Let U = (2*h*D)^2.

Choose distinct fixed primes p_j > U for which B_j(t)-1 has a root.
There are infinitely many prime divisors of the values of C_j*t^m_j-1.
Otherwise taking t divisible by all those primes and sufficiently large
would give a value greater than 1 divisible by none of them. At a root
modulo p_j, F(t) equals j modulo p_j, so F'(t) is a unit since p_j > D
and p_j > j.

Given a positive exponent a_j, uniquely lift the chosen root to

    F(t) ≡ j - p_j^a_j (mod p_j^(2*a_j)).

Each additional digit is obtained from an invertible affine equation
using F'(t). CRT gives a progression of modulus H = product_j
p_j^(2*a_j). The quotient (B_j^d_j-1)/(B_j-1) is congruent to d_j
modulo p_j, hence the exact valuation of B_j-1 and of the j-th window
term is a_j. No other term contributes since p_j > h. For each s from
a_j+1 through 2*a_j the residue of n modulo p_j^s is
p_j^s-p_j^a_j+j-1, strictly above p_j^s/2. These a_j carry levels pay
the full window valuation.

Choose constants theta_j > 0 with 2*sum_j(theta_j) ≤ 1, and set a_j to
floor(theta_j*log(T)/log(p_j)). Then H ≤ T and every integer interval
[T,2T) contains a parameter in the progression. On the progression,

    P+( (B_j-1) / p_j^a_j ) ≤ (B_j-1) / p_j^a_j = O(T^(m_j-theta_j)).

The chosen prime is coprime to the cofactor. The largest prime factor
of the full predecessor is the maximum of p_j and that of the
cofactor, with P+(1) = 1. Taking theta_j = m_j/(2*sum_i(m_i)) gives
the same proportional exponent reduction at every offset.

The modulus exponent 2*a_j is optimal for a certificate based solely
on the specified low digits. When the valuation is a_j, the bottom
a_j endpoint digits represent j-1 < p_j/2 and produce no carries.
Knowing fewer than 2*a_j digits therefore certifies at most a_j-1
carry positions. If at least a_j+1 digits are fixed, any finite
further block can be set to zeros through the same lifting bijection.
If only the bottom a_j digits are fixed, one can first choose the next
digit to be 1, which gives exact valuation and no extra carry. This
does not rule out certificates using other structure of F.

## Preserving the small-prime argument

If beta = 2*sum_j(theta_j) < 1, the progression includes an interval
of L = Θ(T/H) consecutive progression coordinates u, with
t = t_0+H*u. For every prime p not dividing H, this affine change is
invertible modulo all powers of p. Consequently the count of roots,
the uniform distribution of endpoint digits on root lifts, and the
interval residue bound apply in u with L in place of T. The prime
bands depend on L through floor(log(L)/log(p)). Thus the bound
C*h*tau(D)*exp(-c*R) on the bad fraction through L^(1/R) is unchanged.
The excluded primes, those dividing H, are paid by construction.
Taking R so the bad fraction is at most one half yields at least half
the progression parameters paying every prime through L^(1/R), and
hence any endpoint cutoff exponent strictly below (1-beta)/(D*R).
The cofactor exponent in T is at least 1/2, so its size bound does
not force it below this cutoff for R > 2.

## Comparing with the predecessor obstruction

The predecessor obstruction gives a necessary largest-prime exponent
m_j*d_j/(d_j+1) in T. The cofactor size bound beats this exponent with
strict slack exactly when theta_j > m_j/(d_j+1). Write
s_j = D/(d_j*(d_j+1)) for this threshold. Under deterministic
digit-forcing, a power-growing progression and strict savings at all
offsets are possible exactly when sum_j(s_j) < 1/2. At boundary
exponents there is no progression power slack, and hidden constants
would need separate treatment.

For h = 1 the strict condition holds exactly when d_1 > 1. For
h ≥ 2 the sum is at least 1. Indeed select any two degrees x and y.
Their two contributions are at least y/(x+1) and x/(y+1)
respectively. Their sum minus 1 has numerator x*x+y*y-x*y-1
over (x+1)*(y+1). The numerator is nonnegative since it equals
(x-y)^2+x*y-1.

## Using several primes per predecessor

For each branch let S_j be a finite nonempty set of distinct good
primes greater than U with roots of B_j-1. A prime greater than h
cannot occur in two branches, since this would give simultaneous
congruences F(t) ≡ j and F(t) ≡ i modulo it. Impose one exact power
p^a per chosen prime and let q_j be the product of those powers for
branch j. In the deterministic construction the modulus is exactly
(product_j(q_j))^2, regardless of how the factors are split among
primes. Writing q_j = Θ(T^theta_j) gives the same cofactor size bound
and the same budget 2*sum_j(theta_j) ≤ 1. All primes in q_j are paid
and absent from the residual cofactor.

Even if payment costs no extra digits, fixing one root residue per
prime for divisibility alone uses modulus product_j(q_j). Every
branch beating its predecessor obstruction exponent by a strict
power requires theta_j > s_j, yielding sum_j(theta_j) > 1 for h ≥ 2.
The resulting modulus exceeds T by a fixed power, losing the
interval guarantee. This obstruction concerns the single-progression
size guarantee. It leaves open such mechanisms as unusually small
representatives or many simultaneously acceptable CRT classes.

## Certifying payment for most progression parameters

There is a cheaper approach between these two budgets. For any
fixed eta > 0, require the chosen p_j also to satisfy
(2+eta)*(p_j-1)/(2*p_j) > 1. Impose the same target only modulo
p_j^(a_j+1). Then the exact valuations still hold, with progression
modulus G = product_j(p_j^(a_j+1)) = Θ(T^sum_j(theta_j)). Use
b_j = ceil((2+eta)*a_j) additional digits for prime p_j. If

    sum_j(theta_j) + (2+eta)*max_j(theta_j) < 1,

then p_j^b_j ≤ L for all large T, where L = Θ(T/G). The progression
coordinate u runs through all extensions of the selected root
modulo p_j^(a_j+1) to residues modulo p_j^(a_j+1+b_j) as u runs
modulo p_j^b_j, because G/p_j^(a_j+1) is a unit. The lifting
bijection gives b_j independent uniform endpoint digits under this
residue law. Each forces a carry with probability (p_j-1)/(2*p_j),
so the expected number of forced carries exceeds a_j by a fixed
positive proportion. The binomial lower-tail bound makes the
probability of fewer than a_j carries exponentially small in a_j.
Actual interval residue weights are at most twice uniform, so a
union bound ensures full payment for all chosen p_j on a fraction
1-o(1) of parameters. The cofactor bound holds throughout.

For equal theta and h > 2, choosing 0 < eta < h-2 permits
theta > 1/(2*h), improving on the deterministic common reduction.
For other primes the earlier argument applies with L in place of
T; take R giving a bad fraction at most one half and combine the
bounds. A positive fraction pays both the imposed powers and all
primes through L^(1/R), giving any endpoint cutoff exponent strictly
below (1-sum_j(theta_j))/(D*R).

## Exact finite test

Run python check.py to reproduce check.txt. The
fixture uses width 3 and degrees (2, 3, 1), builds the seed roots
and their CRT progression, and checks on two parameters the exact
valuations in both the predecessor factor and the full window, plus
every asserted carry level by direct base-p digit doubling. The
fixture omits the extra fixed coefficient used to prepay primes
through U because it tests the CRT construction alone.

The fixed-degree family and prime-band lemma are in the [preceding proof](../argument.md).
