import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped BigOperators

namespace FermatEnum

def stateNum (K : Finset ℕ) : ℕ := ∏ q ∈ K, (q + 1)

def stateDen (K : Finset ℕ) : ℕ := ∏ q ∈ K, q

def stateMass (K : Finset ℕ) : ℚ := ∏ q ∈ K, (1 + 1 / (q : ℚ))

def upperGap (num den : ℕ) : ℕ := 243 * den - 128 * num

/-- The lower bound used by the integer search, rounded upward. -/
def adaptiveLower (lower num den : ℕ) : ℕ :=
  let gap := upperGap num den
  max lower ((128 * num + gap - 1) / gap)

theorem stateNum_pos (K : Finset ℕ) : 0 < stateNum K :=
  Finset.prod_pos fun q _ => Nat.succ_pos q

theorem stateDen_pos {K : Finset ℕ} (hpos : ∀ q ∈ K, 0 < q) : 0 < stateDen K :=
  Finset.prod_pos hpos

theorem stateNum_insert {K : Finset ℕ} {q : ℕ} (hq : q ∉ K) :
    stateNum (insert q K) = (q + 1) * stateNum K :=
  Finset.prod_insert hq

theorem stateDen_insert {K : Finset ℕ} {q : ℕ} (hq : q ∉ K) :
    stateDen (insert q K) = q * stateDen K :=
  Finset.prod_insert hq

theorem stateMass_eq_num_div {K : Finset ℕ} (hpos : ∀ q ∈ K, 0 < q) :
    stateMass K = (stateNum K : ℚ) / (stateDen K : ℚ) := by
  unfold stateMass stateNum stateDen
  rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have hq' : 0 < (q : ℚ) := by exact_mod_cast hpos q hq
  rw [Nat.cast_add, Nat.cast_one, add_div, div_self hq'.ne']

theorem stateMass_split {S K : Finset ℕ} (hK : K ⊆ S) :
    stateMass K * stateMass (S \ K) = stateMass S := by
  unfold stateMass
  rw [mul_comm]
  exact Finset.prod_sdiff (f := fun q : ℕ => 1 + 1 / (q : ℚ)) hK

private theorem factor_ge_one (q : ℕ) : (1 : ℚ) ≤ 1 + 1 / (q : ℚ) :=
  le_add_of_nonneg_right (by positivity)

theorem stateMass_mono {S K : Finset ℕ} (hK : K ⊆ S) :
    stateMass K ≤ stateMass S := by
  apply Finset.prod_le_prod_of_subset_of_one_le hK
  · intro q hq
    exact zero_le_one.trans (factor_ge_one q)
  · intro q hq hqK
    exact factor_ge_one q

theorem state_upper_gap_pos {S K : Finset ℕ} (hK : K ⊆ S)
    (hpos : ∀ q ∈ S, 0 < q) (hupper : stateMass S < 243/128) :
    0 < upperGap (stateNum K) (stateDen K) := by
  have hden := stateDen_pos (fun q hq => hpos q (hK hq))
  have hden' : 0 < (stateDen K : ℚ) := by exact_mod_cast hden
  have hlt := (stateMass_mono hK).trans_lt hupper
  rw [stateMass_eq_num_div (fun q hq => hpos q (hK hq))] at hlt
  have hcross := (div_lt_div_iff₀ hden' (by norm_num : (0 : ℚ) < 128)).mp hlt
  have hc : 128 * stateNum K < 243 * stateDen K := by
    exact_mod_cast (show (128 : ℚ) * stateNum K < 243 * stateDen K by
      simpa only [mul_comm] using hcross)
  exact Nat.sub_pos_of_lt hc

/-- Algebraic and integer rounding justification for the adaptive lower bound. -/
theorem adaptiveLower_le_of_mass {num den lower q : ℕ} (hden : 0 < den)
    (hq : 0 < q) (hlower : lower ≤ q)
    (hgap : 0 < upperGap num den)
    (hnext : ((num : ℚ) / den) * (1 + 1 / (q : ℚ)) < 243/128) :
    adaptiveLower lower num den ≤ q := by
  unfold adaptiveLower
  dsimp only
  apply max_le hlower
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hgap).mpr
  have hq' : 0 < (q : ℚ) := by exact_mod_cast hq
  have hden' : 0 < (den : ℚ) := by exact_mod_cast hden
  have hrewrite : 1 + 1 / (q : ℚ) = ((q : ℚ) + 1) / q := by
    rw [add_div, div_self hq'.ne']
  rw [hrewrite, div_mul_div_comm, div_lt_div_iff₀ (mul_pos hden' hq')
    (by norm_num : (0 : ℚ) < 128)] at hnext
  have hsub : 128 * num ≤ 243 * den := by
    unfold upperGap at hgap
    omega
  have hcast : ((upperGap num den : ℕ) : ℚ) = 243 * den - 128 * num := by
    simp only [upperGap, Nat.cast_sub hsub, Nat.cast_mul, Nat.cast_ofNat]
  have hmul' : (128 : ℚ) * num < ↑(upperGap num den) * (q : ℚ) := by
    rw [hcast]
    nlinarith only [hnext]
  have hmul : 128 * num < upperGap num den * q := by exact_mod_cast hmul'
  rw [Nat.succ_mul q (upperGap num den), Nat.mul_comm q (upperGap num den)]
  omega

/-- Every unknown member of a support below the upper target passes the
adaptive lower bound at its current known subset. -/
theorem adaptiveLower_le_unknown {S K : Finset ℕ} {lower q : ℕ}
    (hK : K ⊆ S) (hpos : ∀ p ∈ S, 0 < p)
    (hupper : stateMass S < 243/128) (hqS : q ∈ S) (hqK : q ∉ K)
    (hlower : lower ≤ q) :
    adaptiveLower lower (stateNum K) (stateDen K) ≤ q := by
  have hposK : ∀ p ∈ K, 0 < p := fun p hp => hpos p (hK hp)
  have hqTail : q ∈ S \ K := Finset.mem_sdiff.mpr ⟨hqS, hqK⟩
  have hsingle : (1 + 1 / (q : ℚ)) ≤ stateMass (S \ K) := by
    have hm := stateMass_mono (Finset.singleton_subset_iff.mpr hqTail)
    simpa [stateMass] using hm
  have hK0 : 0 ≤ stateMass K := by
    apply Finset.prod_nonneg
    exact fun p _ => zero_le_one.trans (factor_ge_one p)
  have hnext : stateMass K * (1 + 1 / (q : ℚ)) < 243/128 := by
    calc
      _ ≤ stateMass K * stateMass (S \ K) := mul_le_mul_of_nonneg_left hsingle hK0
      _ = stateMass S := stateMass_split hK
      _ < 243/128 := hupper
  rw [stateMass_eq_num_div hposK] at hnext
  exact adaptiveLower_le_of_mass (stateDen_pos hposK) (hpos q hqS) hlower
    (state_upper_gap_pos hK hpos hupper) hnext

end FermatEnum
