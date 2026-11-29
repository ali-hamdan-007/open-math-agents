import Lean

namespace Erdos1052DonorParityCore

/-- A prime factor 2 modulo 3 determines the sign of its powers. -/
theorem residue_two_pow {r : Nat} (hr : r % 3 = 2) (e : Nat) :
    r^e % 3 = if e % 2 = 0 then 1 else 2 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih, hr]
    by_cases h : e % 2 = 0
    · have h' : (e+1) % 2 ≠ 0 := by omega
      simp [h, h']
    · have h' : (e+1) % 2 = 0 := by omega
      simp [h, h']

/-- The exponent is even if the remaining factors and the product are 1 modulo 3. -/
theorem even_val_of_odd_part {r e rem : Nat} (hr : r % 3 = 2) (hrem : rem % 3 = 1)
    (h : (r^e * rem) % 3 = 1) : e % 2 = 0 := by
  rw [Nat.mul_mod, residue_two_pow hr, hrem] at h
  by_cases he : e % 2 = 0
  · exact he
  · simp [he] at h

/-- The exponent is odd if the remaining factors are 1 and the product is 2 modulo 3. -/
theorem odd_val_of_seed {r e rem : Nat} (hr : r % 3 = 2) (hrem : rem % 3 = 1)
    (h : (r^e * rem) % 3 = 2) : e % 2 = 1 := by
  rw [Nat.mul_mod, residue_two_pow hr, hrem] at h
  by_cases he : e % 2 = 0
  · simp [he] at h
  · omega

/-- Cancellation of even and odd valuations in the component identity. -/
theorem odd_simple_total {e seed cross simpleTotal : Nat}
    (balance : e = seed + cross + simpleTotal)
    (he : e % 2 = 0) (hseed : seed % 2 = 1) (hcross : cross % 2 = 0) :
    simpleTotal % 2 = 1 := by omega

/-- An odd finite valuation sum has an odd summand, indexed by its prime. -/
theorem odd_donor {α : Type} (indices : List α) (copies : α → Nat)
    (h : (indices.map copies).sum % 2 = 1) : ∃ p ∈ indices, copies p % 2 = 1 := by
  induction indices with
  | nil => simp at h
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons] at h
    by_cases hp : copies p % 2 = 1
    · exact ⟨p, List.mem_cons_self, hp⟩
    · obtain ⟨q, hq, hodd⟩ := ih (by omega)
      exact ⟨q, List.mem_cons_of_mem p hq, hodd⟩

/-- An odd divisor of the successor of an odd prime has an even positive quotient. -/
theorem donor_size {p z : Nat} (hp : p % 2 = 1) (hz : z % 2 = 1)
    (h : z ∣ p+1) : 2*z-1 ≤ p := by
  obtain ⟨k,hk⟩ := h
  have h2 : 2 ≤ k := by
    by_cases hsmall : 2 ≤ k
    · exact hsmall
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl <;> simp at hk <;> omega
  have hm := Nat.mul_le_mul_left z h2
  omega

#print axioms residue_two_pow
#print axioms even_val_of_odd_part
#print axioms odd_val_of_seed
#print axioms odd_simple_total
#print axioms odd_donor
#print axioms donor_size

end Erdos1052DonorParityCore
