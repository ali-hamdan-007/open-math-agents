import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Erdos1052H3Chain

open scoped BigOperators

private theorem geometric_sum_le (r : ℚ) (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ i ∈ Finset.range m, r ^ i ≤ (1 - r)⁻¹ := by
  rw [inv_eq_one_div]
  apply (le_div_iff₀ (sub_pos.mpr hr1)).mpr
  rw [geom_sum_mul_neg]
  have := pow_nonneg hr0 m
  linarith

/-- Iterating `p (i+1) ≥ 2*p i - 1` gives geometric growth after shifting by one. -/
theorem shifted_geometric_growth (p : ℕ → ℕ) (q i : ℕ)
    (hq : 1 ≤ q) (hzero : p 0 = q) (hstep : ∀ j, 2 * p j ≤ p (j + 1) + 1) :
    2 ^ i * (q - 1) + 1 ≤ p i := by
  induction i with
  | zero => simp [hzero, hq]
  | succ i ih =>
      have hs := hstep i
      have hd := Nat.mul_le_mul_left 2 ih
      have haux : 2 ^ (i + 1) * (q - 1) + 2 ≤ p (i + 1) + 1 := by
        calc
          _ = 2 * (2 ^ i * (q - 1) + 1) := by ring
          _ ≤ 2 * p i := hd
          _ ≤ p (i + 1) + 1 := hs
      omega

/-- The finite geometric tail beginning at exponent one has mass at most one. -/
theorem half_geometric_tail (m : ℕ) :
    (∑ i ∈ Finset.range m, (1 / 2 : ℚ) ^ (i + 1)) ≤ 1 := by
  have hgeom : (∑ i ∈ Finset.range m, (1 / 2 : ℚ) ^ i) ≤ 2 := by
    have h := geometric_sum_le (1 / 2 : ℚ) (by norm_num) (by norm_num) m
    norm_num at h ⊢
    exact h
  calc
    _ = (1 / 2 : ℚ) * ∑ i ∈ Finset.range m, (1 / 2 : ℚ) ^ i := by
      simp_rw [pow_succ]
      rw [Finset.mul_sum]
      ring
    _ ≤ (1 / 2 : ℚ) * 2 := by gcongr
    _ = 1 := by norm_num

/-- The reciprocal tail of a finite chain is at most `1/(q-1)`. -/
theorem reciprocal_chain_bound (p : ℕ → ℕ) (q m : ℕ)
    (hq : 2 ≤ q) (hzero : p 0 = q)
    (hstep : ∀ j, 2 * p j ≤ p (j + 1) + 1) :
    (∑ i ∈ Finset.range m, (1 : ℚ) / p (i + 1)) ≤ 1 / ((q - 1 : ℕ) : ℚ) := by
  calc
    (∑ i ∈ Finset.range m, (1 : ℚ) / p (i + 1))
        ≤ ∑ i ∈ Finset.range m, (1 / ((q - 1 : ℕ) : ℚ)) * (1 / 2 : ℚ) ^ (i + 1) := by
          apply Finset.sum_le_sum
          intro i hi
          have hg := shifted_geometric_growth p q (i + 1) (by omega) hzero hstep
          have hqpos : (0 : ℚ) < ((q - 1 : ℕ) : ℚ) := by
            exact_mod_cast (show 0 < q - 1 by omega)
          have hden : (0 : ℚ) < ((2 ^ (i + 1) * (q - 1) : ℕ) : ℚ) := by
            exact_mod_cast (Nat.mul_pos (pow_pos (by omega) _) (by omega))
          have hcast : ((2 ^ (i + 1) * (q - 1) : ℕ) : ℚ) ≤ p (i + 1) := by
            exact_mod_cast (show 2 ^ (i + 1) * (q - 1) ≤ p (i + 1) by omega)
          calc
            (1 : ℚ) / p (i + 1) ≤ 1 / ((2 ^ (i + 1) * (q - 1) : ℕ) : ℚ) :=
              one_div_le_one_div_of_le hden hcast
            _ = (1 / ((q - 1 : ℕ) : ℚ)) * (1 / 2 : ℚ) ^ (i + 1) := by
              rw [Nat.cast_mul, Nat.cast_pow]
              norm_num [div_eq_mul_inv, mul_inv_rev, inv_pow]
              left
              rw [← inv_pow]
              congr 1
              norm_num
    _ = (1 / ((q - 1 : ℕ) : ℚ)) * ∑ i ∈ Finset.range m, (1 / 2 : ℚ) ^ (i + 1) := by
      rw [Finset.mul_sum]
    _ ≤ (1 / ((q - 1 : ℕ) : ℚ)) * 1 := by
      exact mul_le_mul_of_nonneg_left (half_geometric_tail m) (by positivity)
    _ = 1 / ((q - 1 : ℕ) : ℚ) := by ring

/-- Exact constants converting the chain bound to the leaf-denominator bound. -/
theorem chain_constant_bound (q : ℕ) (hq : 13 ≤ q) :
    (1 : ℚ) / q + 1 / ((q - 1 : ℕ) : ℚ) ≤ 25 / (12 * q) ∧
      25 / (12 * q : ℚ) ≤ ((25 / 12 : ℚ) * (14 / 13)) / (q + 1) := by
  have hq0 : (0 : ℚ) < q := by positivity
  have hqm1 : (0 : ℚ) < ((q - 1 : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < q - 1 by omega)
  have hqp1 : (0 : ℚ) < q + 1 := by positivity
  constructor
  · field_simp
    norm_cast
    omega
  · field_simp
    norm_cast
    omega

end Erdos1052H3Chain

#print axioms Erdos1052H3Chain.shifted_geometric_growth
#print axioms Erdos1052H3Chain.half_geometric_tail
#print axioms Erdos1052H3Chain.reciprocal_chain_bound
#print axioms Erdos1052H3Chain.chain_constant_bound

