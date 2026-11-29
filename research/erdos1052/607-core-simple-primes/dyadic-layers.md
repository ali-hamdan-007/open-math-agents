# Twenty-two excluded dyadic levels in the rank-two branch

Assume the exact 607-core H3 hypotheses, exactly two repeated odd primes, and that 3967 is not simple. The [rank-two certificate](TwoPrime.md) restricts the smaller repeated prime to a list of 16 primes; none is 1 modulo 512. The other repeated prime is the unique negative-modulo-three prime r in the seed. In particular every positive-modulo-three prime divisor q of F_h=2^(2^h)+1 is simple. Indeed a prime factor of F_h has order of 2 equal to 2^(h+1), is 1 modulo 8, and 2 is a square modulo it. Thus 2^(h+2) divides q−1, ruling out every prime in the 16-element list. A positive-modulo-three q cannot be r.

For the following h the branch is impossible for every odd cofactor u:
    
    7, 9, 10, 11, 12, 13, 15, 16, 17, 25, 27, 30, 36, 38, 39, 42, 63, 66, 150, 201, 207, 226.

The verifier uses two types of certificate. A positive prime factor q of F_h has a successor q+1 divisible by a small odd prime that is absent or whose valuation is already consumed by another component. This contradicts q being simple. Alternatively, two coprime divisors of F_h, each 2 modulo 3, require distinct negative-modulo-three primes. In the second test the divisors may themselves be composite. Both alternatives use F_h dividing the full seed because u is odd.

Run `python verify_dyadic_layers.py` beside dyadic-layers.json. Primality for positive witnesses is established recursively from certified factors of q−1 exceeding its square root in product and the Pocklington congruences. Initial numerical candidates came from a direct scan of k·2^e+1 with odd k<10000 and 9≤e≤240, [OEIS A023394](https://oeis.org/A023394), and the listed [Fermat factorizations](https://mathworld.wolfram.com/FermatNumber.html). All reported divisibilities and prime certificates are checked from integers without network access. The enumeration is sufficient, not exhaustive. Other dyadic levels and the 3967-simple branch remain open. These results have a computational and paper check.
