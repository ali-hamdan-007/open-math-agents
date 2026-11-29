import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Basic

/-! Residues left by the exact forbidden-divisor list in the exponent-eleven H1. -/

namespace Erdos1052E11.Residues

/-- The forbidden odd divisors in the H1 antecedent of merged reduction #46126. -/
def forbidden : Finset ℕ :=
  {4, 6, 15, 16, 17, 10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38,
        39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82,
        83, 85, 86, 91, 94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133,
        134, 141, 142, 143, 146, 147, 149, 152, 155, 157}

/-- Every list entry has smaller two-adic valuation than 128. -/
private theorem gcd_blocks : ∀ d ∈ forbidden, ¬ Nat.gcd 128 (2 * d) ∣ d := by
  decide +kernel

/-- No restriction from the H1 forbidden list eliminates a multiple of 128. -/
theorem allowed_of_dvd128 {a : ℕ} (ha : 128 ∣ a) :
    ∀ d ∈ forbidden, a % (2 * d) ≠ d := by
  intro d hd hmod
  have hdpos : 0 < d := by
    exact (show ∀ d ∈ forbidden, 0 < d by decide +kernel) d hd
  have hmod' : a ≡ d [MOD 2 * d] := by
    unfold Nat.ModEq
    rwa [Nat.mod_eq_of_lt (by omega : d < 2 * d)]
  have hG : Nat.gcd 128 (2 * d) ∣ a := (Nat.gcd_dvd_left _ _).trans ha
  have h := hmod'.of_dvd (Nat.gcd_dvd_right 128 (2 * d))
  unfold Nat.ModEq at h
  rw [Nat.mod_eq_zero_of_dvd hG] at h
  exact gcd_blocks d hd (Nat.dvd_of_mod_eq_zero h.symm)

/-- The excluded modulo-four and the odd-divisibility conditions allow unbounded exponents. -/
theorem residue_restrictions_unbounded (A : ℕ) :
    ∃ a : ℕ, A < a ∧ a % 4 ≠ 2 ∧ ¬ Odd a ∧
      ∀ d ∈ forbidden, a % (2 * d) ≠ d := by
  let a := 128 * (A + 1)
  have h128 : 128 ∣ a := ⟨A + 1, rfl⟩
  have h4 : a % 4 = 0 := Nat.mod_eq_zero_of_dvd ((by decide : 4 ∣ (128 : ℕ)).trans h128)
  have h2 : a % 2 = 0 := Nat.mod_eq_zero_of_dvd ((by decide : 2 ∣ (128 : ℕ)).trans h128)
  refine ⟨a, by dsimp [a]; omega, by omega, ?_, allowed_of_dvd128 h128⟩
  rw [Nat.odd_iff]
  omega

end Erdos1052E11.Residues

#print axioms Erdos1052E11.Residues.allowed_of_dvd128
#print axioms Erdos1052E11.Residues.residue_restrictions_unbounded
