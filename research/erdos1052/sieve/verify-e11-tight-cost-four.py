"""Exclude all closed supports of cost at most four in the narrow interval."""
from fractions import Fraction
import verify_two_unsupplied as proof

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    proof.HIGH = Fraction(6561, 4096)
    proof.LOW = proof.HIGH - Fraction(1, 2 ** 105)
    proof.CUTOFF = 2 ** 160
    print(proof.certify(4, set(), tips=0))
