import Mathlib.Data.Nat.Factorization.Basic

/-! Dyadic cost of the certified 37-prime window witness. -/
namespace FermatWindowWitness
open Finset

def support : Finset ℕ := {5, 11, 19, 23, 31, 37, 43, 73, 127, 367, 733, 3967, 5503, 6143, 7933, 8191, 9343, 24571, 131071, 524287, 562943, 1048447, 1048573, 2096893, 2251771, 18014167, 67108351, 532610821, 536866807, 2147483647, 2885156863, 206116487167, 4363147845631, 21543214371967, 70368206127103, 139620731060191, 6050595174612997}

/-- Computing a valuation candidate by gcd avoids general integer factorization. -/
private def candidate (p : ℕ) := Nat.log2 (Nat.gcd (2^64) (p+1))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem dyadic_count : (∑ p ∈ support, (p+1).factorization 2) = 264 := by
  have powers : ∀ p ∈ support, 2 ^ candidate p ∣ p+1 ∧ ¬2 ^ (candidate p+1) ∣ p+1 := by
    decide +kernel
  calc
    _ = ∑ p ∈ support, candidate p := by
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨lo,hi⟩ := powers p hp
      have a : candidate p ≤ (p+1).factorization 2 := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mp lo
      have b : ¬candidate p + 1 ≤ (p+1).factorization 2 :=
        fun h => hi ((Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr h)
      omega
    _ = 264 := by decide +kernel

end FermatWindowWitness

#print axioms FermatWindowWitness.dyadic_count
