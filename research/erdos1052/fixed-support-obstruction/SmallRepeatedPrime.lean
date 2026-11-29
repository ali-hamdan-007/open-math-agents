import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace FixedRepeatedCard

/-- Failure of the exact admissibility test forces a quadratic-size member. -/
theorem small_member_of_failure (S : Finset ℕ) (hk : 2 ≤ S.card)
    (hfail : ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)) :
    ∃ z ∈ S, z < 526 * S.card * (S.card + 3) := by
  by_contra! h
  apply hfail
  have hbig : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z := by
    intro z hz
    have hh := h z hz
    have hA : 1 ≤ 526 * S.card := by omega
    have hB : S.card + 3 ≤ 526 * S.card * (S.card + 3) := by
      simpa using Nat.mul_le_mul_right (S.card + 3) hA
    constructor
    · nlinarith
    · omega
  refine ⟨hbig, ?_⟩
  let k : ℚ := S.card
  let A : ℚ := 526 * k
  let b : ℚ := 1 - 1 / A
  have hk' : (2 : ℚ) ≤ k := by dsimp [k]; exact_mod_cast hk
  have hA : 1 < A := by dsimp [A]; linarith
  have hb : 0 < b := by
    dsimp [b]
    have := (div_lt_one (by linarith : (0 : ℚ) < A)).2 hA
    linarith
  have hfac : ∀ z ∈ S,
      ((z : ℚ) + 1) / ((z : ℚ) - 2 - k) ≤ 1 / b := by
    intro z hz
    have hz0 : k + 3 ≤ (z : ℚ) := by dsimp [k]; exact_mod_cast (hbig z hz).2
    have hzA : A * (k + 3) ≤ (z : ℚ) := by dsimp [A, k]; exact_mod_cast h z hz
    apply (div_le_div_iff₀ (by linarith) hb).2
    dsimp [b]
    field_simp [show (0 : ℚ) < A by linarith]
    nlinarith
  calc
    _ ≤ ∏ _z ∈ S, (1 / b) :=
      Finset.prod_le_prod (fun z hz => by
        have := (hbig z hz).2
        have : k + 3 ≤ (z : ℚ) := by dsimp [k]; exact_mod_cast this
        exact div_nonneg (by positivity) (by linarith)) hfac
    _ = 1 / b ^ S.card := by simp
    _ ≤ 2101 / 2097 := by
      have hbern := one_add_mul_sub_le_pow (by linarith : (-1 : ℚ) ≤ b) S.card
      have hbk : 1 + (S.card : ℚ) * (b - 1) = 525 / 526 := by
        change 1 + k * ((1 - 1 / (526*k)) - 1) = 525 / 526
        field_simp [show k ≠ 0 by linarith]
        ring
      rw [hbk] at hbern
      apply (div_le_div_iff₀ (pow_pos hb _) (by norm_num)).2
      linarith

/-- At fixed cardinality it suffices to handle each bounded repeated-prime base separately. -/
theorem bound_of_fixed_member (good : ℕ → Finset ℕ → Prop) (v : ℕ → ℕ)
    (hcard : ∀ n S, good n S → 2 ≤ S.card)
    (hfail : ∀ n S, good n S → ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097))
    (hfixed : ∀ k p : ℕ, p < 526 * k * (k + 3) →
      ∃ B : ℕ, ∀ n S, good n S → S.card = k → p ∈ S → v n ≤ B) :
    ∃ f : ℕ → ℕ, ∀ n S, good n S → v n ≤ f S.card := by
  classical
  let bound (k p : ℕ) : ℕ :=
    if hp : p < 526 * k * (k + 3) then (hfixed k p hp).choose else 0
  refine ⟨fun k => (Finset.range (526 * k * (k + 3))).sup (bound k), ?_⟩
  intro n S hg
  obtain ⟨p, hpS, hp⟩ := small_member_of_failure S (hcard n S hg) (hfail n S hg)
  have hle : v n ≤ bound S.card p := by
    simpa [bound, hp] using (hfixed S.card p hp).choose_spec n S hg rfl hpS
  exact hle.trans (Finset.le_sup (f := bound S.card) (Finset.mem_range.mpr hp))

end FixedRepeatedCard
