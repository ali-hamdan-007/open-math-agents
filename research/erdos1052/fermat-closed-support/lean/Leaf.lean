import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace FermatEnum

set_option maxHeartbeats 1000000 in
private theorem reciprocal_loss_mul_le {x y : ℚ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    1 - 1 / (x * y) ≤ (1 - 1 / x) + (1 - 1 / y) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have hx1 : 1 / x ≤ 1 := (div_le_iff₀ hx0).mpr (by simpa using hx)
  have hy1 : 1 / y ≤ 1 := (div_le_iff₀ hy0).mpr (by simpa using hy)
  calc
    1 - 1 / (x * y) = (1 - 1 / x) + (1 / x) * (1 - 1 / y) := by
      rw [← one_div_mul_one_div x y, mul_sub, mul_one, ← add_sub_assoc, sub_add_cancel]
    _ ≤ (1 - 1 / x) + 1 * (1 - 1 / y) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hx1 (sub_nonneg.mpr hy1))
    _ = _ := by rw [one_mul]

/-- Reciprocal loss of a product is bounded by the sum of its factor losses. -/
theorem reciprocal_loss_le_sum {ι : Type*} (s : Finset ι) (mass loss : ι → ℚ)
    (hmass : ∀ i ∈ s, 1 ≤ mass i)
    (hloss : ∀ i ∈ s, 1 - 1 / mass i ≤ loss i) :
    1 - 1 / (∏ i ∈ s, mass i) ≤ ∑ i ∈ s, loss i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have ht : ∀ j ∈ t, 1 ≤ mass j := fun j hj => hmass j (Finset.mem_insert_of_mem hj)
    have hprod : 1 ≤ ∏ j ∈ t, mass j := Finset.one_le_prod ht
    have hi1 := hmass i (Finset.mem_insert_self i t)
    have hil := hloss i (Finset.mem_insert_self i t)
    have htl := ih ht (fun j hj => hloss j (Finset.mem_insert_of_mem hj))
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (reciprocal_loss_mul_le hi1 hprod).trans (add_le_add hil htl)

/-- Quantized per-chain bounds only need to dominate the individual losses.
The total may also contain extra fallback terms. -/
theorem quantized_loss {ι : Type*} (s : Finset ι) (mass loss : ι → ℚ)
    (units : ι → ℕ) (scale total : ℕ) (hscale : 0 < scale)
    (hmass : ∀ i ∈ s, 1 ≤ mass i)
    (hloss : ∀ i ∈ s, 1 - 1 / mass i ≤ loss i)
    (hround : ∀ i ∈ s, loss i ≤ (units i : ℚ) / scale)
    (htotal : (∑ i ∈ s, units i) ≤ total) :
    1 - 1 / (∏ i ∈ s, mass i) ≤ (total : ℚ) / scale := by
  have hscale' : (0 : ℚ) < scale := by exact_mod_cast hscale
  calc
    1 - 1 / (∏ i ∈ s, mass i) ≤ ∑ i ∈ s, (units i : ℚ) / scale :=
      reciprocal_loss_le_sum s mass _ hmass (fun i hi => (hloss i hi).trans (hround i hi))
    _ = (↑(∑ i ∈ s, units i) : ℚ) / scale := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, Nat.cast_sum]
    _ ≤ (total : ℚ) / scale :=
      div_le_div_of_nonneg_right (by exact_mod_cast htotal) hscale'.le

/-- Soundness of the integer pruning comparison. A negative or zero residual
scale cannot pass the comparison, so its positivity is derived internally. -/
theorem prune_of_loss (num den edge window scale total : ℕ) (tail : ℚ)
    (hden : 0 < den) (hwindow : 0 < window) (hscale : 0 < scale) (htail : 0 < tail)
    (hloss : 1 - 1 / tail ≤ (total : ℚ) / scale)
    (hprune : num * window * scale < den * edge * (scale - total)) :
    ((num : ℚ) / den) * tail < (edge : ℚ) / window := by
  have hts : total < scale := by
    by_contra! ht
    rw [Nat.sub_eq_zero_of_le ht, Nat.mul_zero] at hprune
    exact (Nat.not_lt_zero _) hprune
  have hden' : (0 : ℚ) < den := by exact_mod_cast hden
  have hwindow' : (0 : ℚ) < window := by exact_mod_cast hwindow
  have hscale' : (0 : ℚ) < scale := by exact_mod_cast hscale
  have hedge : (0 : ℚ) ≤ edge := by exact_mod_cast (Nat.zero_le edge)
  have hprune' : (num : ℚ) * window * scale <
      (den : ℚ) * edge * ((scale : ℚ) - total) := by
    simpa only [Nat.cast_mul, Nat.cast_sub hts.le] using
      (show ((num * window * scale : ℕ) : ℚ) <
        ((den * edge * (scale - total) : ℕ) : ℚ) from Nat.cast_lt.mpr hprune)
  have hratio : (num : ℚ) / den <
      ((edge : ℚ) / window) * (1 - (total : ℚ) / scale) := by
    have hrewrite : (1 - (total : ℚ) / scale) = ((scale : ℚ) - total) / scale := by
      rw [sub_div, div_self hscale'.ne']
    rw [hrewrite, div_mul_div_comm, div_lt_div_iff₀ hden' (mul_pos hwindow' hscale')]
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hprune'
  have hcomp : 1 - (total : ℚ) / scale ≤ 1 / tail := by linarith
  have hratio' : (num : ℚ) / den < ((edge : ℚ) / window) * (1 / tail) :=
    hratio.trans_le (mul_le_mul_of_nonneg_left hcomp (div_nonneg hedge hwindow'.le))
  calc
    ((num : ℚ) / den) * tail < (((edge : ℚ) / window) * (1 / tail)) * tail :=
      mul_lt_mul_of_pos_right hratio' htail
    _ = (edge : ℚ) / window := by
      rw [mul_assoc, div_mul_cancel₀ _ htail.ne', mul_one]

/-- Width-79 specialization of the integer comparison used by the bounded search. -/
theorem bounded_prune (num den total : ℕ) (tail : ℚ)
    (hden : 0 < den) (htail : 0 < tail)
    (hloss : 1 - 1 / tail ≤ (total : ℚ) / (2 ^ 150 : ℕ))
    (hprune : num * 2 ^ 79 * 2 ^ 150 <
      den * (243 * 2 ^ 72 - 1) * (2 ^ 150 - total)) :
    ((num : ℚ) / den) * tail < 243 / 128 - 1 / 2 ^ 79 := by
  convert prune_of_loss num den (243 * 2 ^ 72 - 1) (2 ^ 79) (2 ^ 150) total tail
    hden (by decide) (by decide) htail hloss hprune using 1
  norm_num

end FermatEnum
