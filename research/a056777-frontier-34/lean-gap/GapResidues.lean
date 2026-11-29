import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.ZMod.Basic

namespace A056777OddSquarefreeThreeFive

def gapH (p : ℤ) : ℤ := p ^ 2 + p + 1
def gapA (p : ℤ) : ℤ := p ^ 2 + p - 1
def gapCubic (p q x : ℤ) : ℤ :=
  2 * x ^ 3 - (gapH p * (q + 1) + 2 * p ^ 3) * x ^ 2 +
  (2 * p ^ 4 + 2 * p ^ 3 * q + gapH p * (q + 1) - 2) * x -
  2 * p ^ 4 * q - 24
def gapRemainder (p q d : ℤ) : ℤ :=
  -(4 * d ^ 2 + 6 * d) * p - 4 * d * p * q +
  2 * d * q ^ 2 + 4 * d ^ 2 * q + 2 * d ^ 3 + 4 * d - 24

theorem gapCubic_factor (p q a b c x : ℤ)
    (hL : 2 * (a + b + c) = (p ^ 2 + p + 1) * (q + 1) + 2 * p ^ 3)
    (hM : a * b + a * c + b * c + 1 = p ^ 3 * (p + q - 1) + (a + b + c))
    (hZ : a * b * c = p ^ 4 * q + 12) :
    gapCubic p q x = 2 * (x - a) * (x - b) * (x - c) := by
  unfold gapCubic gapH
  linear_combination x ^ 2 * hL - x * hL - 2 * x * hM + 2 * hZ

theorem gapCubic_at_q (p q : ℤ) :
    -gapCubic p q q = gapA p * (q ^ 3 - q) + 24 := by
  unfold gapCubic gapH gapA
  ring

def gapQuotient (p q d : ℤ) : ℤ :=
  d ^ 2 + 2 * d * p ^ 2 + 7 * d + p * (-(2 * d ^ 2) - 4 * d) +
  (-d ^ 2 + d + p * (-(2 * d) - 2) + 3) * q - 2 * d * q ^ 2 - q ^ 3 +
  2 * (p - 1) * (q + d)

theorem gapCubic_remainder (p q d : ℤ) :
    gapCubic p q (q + d) = gapA p * gapQuotient p q d + gapRemainder p q d := by
  unfold gapCubic gapH gapA gapQuotient gapRemainder
  ring

theorem gapRemainder_dvd (p q a b c : ℤ)
    (hL : 2 * (a + b + c) = (p ^ 2 + p + 1) * (q + 1) + 2 * p ^ 3)
    (hM : a * b + a * c + b * c + 1 = p ^ 3 * (p + q - 1) + (a + b + c))
    (hZ : a * b * c = p ^ 4 * q + 12) :
    gapA p ∣ gapRemainder p q (a - q) := by
  refine ⟨-gapQuotient p q (a - q), ?_⟩
  have h := gapCubic_remainder p q (a - q)
  have ha : gapCubic p q (q + (a - q)) = 0 := by
    rw [gapCubic_factor p q a b c _ hL hM hZ]
    ring
  rw [ha] at h
  linarith only [h]

theorem gapInteger_ge (K : ℤ) (hpos : 0 < K) (h16 : K % 16 = 4)
    (h5 : K % 5 = 2 ∨ K % 5 = 3) : 52 ≤ K := by
  omega

#print axioms gapCubic_factor
#print axioms gapCubic_at_q
#print axioms gapCubic_remainder
#print axioms gapRemainder_dvd
#print axioms gapInteger_ge

end A056777OddSquarefreeThreeFive
