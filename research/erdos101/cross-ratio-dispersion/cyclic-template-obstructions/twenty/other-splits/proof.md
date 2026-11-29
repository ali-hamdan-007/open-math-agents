# Order 88: remaining 9+11 and 10+10 splits

The prior energy and reflection checks leave eight positive-excess signatures for these splits. They have just two odd excess targets, with multiset of excesses (7,4) at 9+11 and either (7,5) or (6,6) at 10+10. The even signatures need not be distinguished.

Translate the anchors by 1 if necessary to make the smaller class even; this translates all target values by 2, preserving their parities. In Z/8 write a_i, b_i (i∈Z/4) for the numbers of anchors above 2i and 2i+1 respectively. Every mod-8 residue has eleven lifts, each requiring two representations, so its projected restricted count must be at least 22. For the odd residue 2t+1 the exact count is sum a_i b_{t-i}. Its excess above 22 must, over the four odd residues, be the multiset {0,0,h,l} if the two odd target classes are distinct mod 8, or {0,0,0,h+l} if they coincide. For an even residue 2t the exact count is the sum of two same-parity terms. A pair of distinct even rows i,j contributes a_i a_j at t=i+j; a same-row pair contributes binomial(a_i,2) at t=2i. Odd rows contribute identically with t shifted by 1. All indices here are modulo 4.

small8.py enumerates every ordered four-tuple a of nonnegative integers of sum k and b of sum 20−k. The only k values here are 9,10, so the capacity 11 is automatic. No affine normalization other than choosing the parity names is used.

| Split | Odd excesses | Row pairs satisfying odd totals | Also satisfy every even lower bound |
|---|---|---:|---:|
| 9+11 | 7,4 | 208 | 0 |
| 10+10 | 7,5 | 64 | 0 |
| 10+10 | 6,6 | 808 | 0 |

This excludes all eight signatures. Run python3 small8.py. The output is recorded in stats8.txt.

## Independent check at order 22

Project onto parity and residue modulo 11. Normalize the first odd excess target to be at residue zero modulo 11, and the second to be at residue zero or one. This is permissible by scaling by a unit and translating, since the induced map on sums is t↦ut+2c and 2 is invertible modulo 11. Parity class names can still be swapped by translating by 11. The eleven entries of each parity profile are between zero and four. The odd-target convolution must be identically 8 plus spikes h,l at those two normalized residues. Its DFT over F89 with primitive eleventh root 2 has no zero entries for all six right sides (verified in mod22.cpp). Therefore the DFT of each minority profile uniquely determines the majority DFT and hence that profile. Enumerate every minority profile, reject an inverse profile outside capacity or with wrong sum, explicitly check exact integer cross-convolution and test all eleven even restricted-sum lower bounds of eight. All six cases reject. Compile g++ -O3 -std=c++17 -Wall -Wextra -Werror mod22.cpp -o mod22, then run ./mod22. stats22.txt records the totals for minority profiles, bounded integer candidates, and even-target survivors.
