import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.Fermat
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

-- This replay includes the upstream bound lemmas verbatim, so it needs
-- only the pinned Mathlib checkout. Truncation.lean imports their original module.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1
theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

theorem B_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((b : ℚ) + 1) / ((b : ℚ) - 1) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 1) := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1

namespace Erdos1052C11
theorem quad_tail : ∀ (n : ℕ) (Q : Finset ℕ) (X : ℕ), Q.card = n → 4 ≤ X → (∀ q ∈ Q, X ≤ q + 1) →
    (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 4 * (q + 1) ≤ q' + 1) →
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 3 * (X : ℚ) / (3 * (X : ℚ) - 8) := by
  intro n
  induction n with
  | zero =>
    intro Q X hQ hX _ _
    have hX' : (4 : ℚ) ≤ X := by exact_mod_cast hX
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q X hcard hX hge hq4
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqQ, hqmin⟩ : ∃ q ∈ Q, ∀ p ∈ Q, q ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have hXq : X ≤ q + 1 := hge q hqQ
    have ih' := ih (Q.erase q) (4 * (q + 1)) (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl)
      (by omega)
      (fun x hx => hq4 q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hq4 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have hX' : (4 : ℚ) ≤ X := by exact_mod_cast hX
    have hXq' : (X : ℚ) ≤ (q : ℚ) + 1 := by exact_mod_cast hXq
    have hB0 : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hqQ]
    calc ((q : ℚ) + 1) / ((q : ℚ) - 1) * ∏ x ∈ Q.erase q, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) *
            (3 * ((4 * (q + 1) : ℕ) : ℚ) / (3 * ((4 * (q + 1) : ℕ) : ℚ) - 8)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ 3 * ((q : ℚ) + 1) / (3 * ((q : ℚ) + 1) - 8) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ 3 * (X : ℚ) / (3 * (X : ℚ) - 8) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith


end Erdos1052C11

namespace Fermat0919

open scoped BigOperators

-- Weighted variant of the upstream path_bound induction.
private theorem weighted_path_bound_card (g : ℕ → ℕ) (w β : ℕ → ℚ) :
    ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 0 ≤ w p) →
    (∀ p ∈ P, w p ≤ β p) →
    (∀ p ∈ P, g p ∈ P → w (g p) * β p ≤ β (g p)) →
    ∏ p ∈ P, w p ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hlt hinj hw hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hw p (hmem p hp))
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hw x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).trans
          (hβ x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1)
    have key : w q * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, w p
        = w q * ∏ p ∈ P.erase q, w p :=
          (Finset.mul_prod_erase P w hqP).symm
      _ ≤ w q * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' (hw q hqP)
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

theorem weighted_path_bound (g : ℕ → ℕ) (w β : ℕ → ℚ) (P : Finset ℕ)
    (hlt : ∀ p ∈ P, g p ∈ P → g p < p)
    (hinj : ∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p')
    (hw : ∀ p ∈ P, 0 ≤ w p) (hβ : ∀ p ∈ P, w p ≤ β p)
    (hstep : ∀ p ∈ P, g p ∈ P → w (g p) * β p ≤ β (g p)) :
    ∏ p ∈ P, w p ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q :=
  weighted_path_bound_card g w β P.card P rfl hlt hinj hw hβ hstep

end Fermat0919

namespace FermatAllocation

open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (B_step B_anti one_add_le_B)

def abundanceFactor (x : ℕ) : ℚ := 1 + 1 / (x : ℚ)

def chainCap (x : ℕ) : ℚ := ((x : ℚ) + 1) / ((x : ℚ) - 1)

def chainProduct (xs : List ℕ) : ℚ := (xs.map abundanceFactor).prod

def ChainGrowth (x y : ℕ) : Prop := 2 * x ≤ y + 1

theorem abundanceFactor_eq (x : ℕ) (hx : 0 < x) :
    abundanceFactor x = ((x : ℚ) + 1) / x := by
  have hxq : (0 : ℚ) < x := by exact_mod_cast hx
  unfold abundanceFactor
  field_simp

theorem chainCap_antitone {x y : ℕ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    chainCap y ≤ chainCap x :=
  B_anti hx hxy

private theorem abundanceFactor_nonneg (x : ℕ) : 0 ≤ abundanceFactor x := by
  unfold abundanceFactor
  positivity

/-- A finite upward chain, including its terminal root, satisfies the rational product cap. -/
theorem chainProduct_le_cap (x : ℕ) (xs : List ℕ) (hx : 2 ≤ x)
    (hg : (x :: xs).IsChain ChainGrowth) :
    chainProduct (x :: xs) ≤ chainCap x := by
  induction xs generalizing x with
  | nil =>
    simpa [chainProduct, abundanceFactor, chainCap] using (one_add_le_B hx)
  | cons y ys ih =>
    obtain ⟨hxy, hyys⟩ := List.isChain_cons_cons.mp hg
    have hy : 2 ≤ y := by
      change 2 * x ≤ y + 1 at hxy
      omega
    change abundanceFactor x * chainProduct (y :: ys) ≤ chainCap x
    calc
      _ ≤ abundanceFactor x * chainCap y :=
        mul_le_mul_of_nonneg_left (ih y hy hyys) (abundanceFactor_nonneg x)
      _ ≤ _ := B_step hx hxy

/-- A lower bound for the first parent can replace the minimum from the doubling step. -/
theorem chainProduct_le_parent_cap (x y m : ℕ) (ys : List ℕ)
    (hm : 2 ≤ m) (hmy : m ≤ y) (hg : (y :: ys).IsChain ChainGrowth) :
    chainProduct (x :: y :: ys) ≤ abundanceFactor x * chainCap m := by
  change abundanceFactor x * chainProduct (y :: ys) ≤ _
  apply mul_le_mul_of_nonneg_left _ (abundanceFactor_nonneg x)
  exact (chainProduct_le_cap y ys (hm.trans hmy) hg).trans (chainCap_antitone hm hmy)

/-- For Mersenne roots with distinct odd exponents, the denominators (q+1)
grow at least fourfold. Apply the upstream finite product bound with (D=2^e). -/
theorem mersenneRoots_le_tailCap (roots : Finset ℕ) (e : ℕ) (he : 2 ≤ e)
    (hroot : ∀ q ∈ roots, ∃ a : ℕ, e ≤ a ∧ a % 2 = 1 ∧ q + 1 = 2 ^ a) :
    (∏ q ∈ roots, chainCap q) ≤
      3 * ((2 ^ e : ℕ) : ℚ) / (3 * ((2 ^ e : ℕ) : ℚ) - 8) := by
  unfold chainCap
  apply Erdos1052C11.quad_tail roots.card roots (2 ^ e) rfl
  · exact (show 4 = (2 : ℕ) ^ 2 by decide).le.trans
      (Nat.pow_le_pow_right (by decide) he)
  · intro q hq
    obtain ⟨a, hea, _, ha⟩ := hroot q hq
    rw [ha]
    exact Nat.pow_le_pow_right (by decide) hea
  · intro q hq q' hq' hlt
    obtain ⟨a, _, hao, ha⟩ := hroot q hq
    obtain ⟨b, _, hbo, hb⟩ := hroot q' hq'
    rw [ha, hb]
    have hab : a < b := by
      by_contra! hba
      have hp : (2 : ℕ) ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hba
      omega
    have hab2 : a + 2 ≤ b := by omega
    calc
      4 * (2 : ℕ) ^ a = 2 ^ (a + 2) := by rw [pow_add]; ring
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hab2

theorem chainCap_ge_one {q : ℕ} (hq : 2 ≤ q) : 1 ≤ chainCap q := by
  have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hq
  unfold chainCap
  exact (le_div_iff₀ (by linarith)).mpr (by linarith)

private theorem cutoff_budget :
    chainCap (2 ^ 96) ^ 100 *
      (3 * ((2 ^ 96 : ℕ) : ℚ) / (3 * ((2 ^ 96 : ℕ) : ℚ) - 8)) <
      1 + 1 / (2 : ℚ) ^ 81 := by
  decide +kernel

/-- The clipped terminal weights are small when the high uncharged roots are
odd Mersenne roots and the other roots number at most one hundred. -/
theorem clipped_roots_budget (roots : Finset ℕ) (pureHigh : ℕ → Prop)
    [DecidablePred pureHigh]
    (hrest : (roots.filter (fun q => ¬ pureHigh q)).card ≤ 100)
    (hHigh : ∀ q ∈ roots.filter pureHigh, 2 ^ 96 ≤ q)
    (hMersenne : ∀ q ∈ roots.filter pureHigh,
      ∃ a : ℕ, 96 ≤ a ∧ a % 2 = 1 ∧ q + 1 = 2 ^ a) :
    (∏ q ∈ roots, chainCap (max q (2 ^ 96))) < 1 + 1 / (2 : ℚ) ^ 81 := by
  have hM : 2 ≤ (2 : ℕ) ^ 96 := by norm_num
  let b : ℕ → ℚ := fun q => chainCap (max q (2 ^ 96))
  let high := roots.filter pureHigh
  let rest := roots.filter (fun q => ¬ pureHigh q)
  have hRestProd : (∏ q ∈ rest, b q) ≤ chainCap (2 ^ 96) ^ 100 := by
    calc
      _ ≤ ∏ _q ∈ rest, chainCap (2 ^ 96) := by
        apply Finset.prod_le_prod
        · intro q _
          exact zero_le_one.trans (chainCap_ge_one (hM.trans (le_max_right _ _)))
        · intro q _
          exact chainCap_antitone hM (le_max_right _ _)
      _ = chainCap (2 ^ 96) ^ rest.card := by rw [Finset.prod_const]
      _ ≤ _ := pow_le_pow_right₀ (chainCap_ge_one hM) hrest
  have hHighProd : (∏ q ∈ high, b q) ≤
      3 * ((2 ^ 96 : ℕ) : ℚ) / (3 * ((2 ^ 96 : ℕ) : ℚ) - 8) := by
    have hEq : (∏ q ∈ high, b q) = ∏ q ∈ high, chainCap q := by
      apply Finset.prod_congr rfl
      intro q hq
      change chainCap (max q (2 ^ 96)) = chainCap q
      rw [max_eq_left (hHigh q hq)]
    rw [hEq]
    exact mersenneRoots_le_tailCap high 96 (by decide) hMersenne
  have hHighNonneg : (0 : ℚ) ≤ ∏ q ∈ high, b q := by
    apply Finset.prod_nonneg
    intro q _
    exact zero_le_one.trans (chainCap_ge_one (hM.trans (le_max_right _ _)))
  change (∏ q ∈ roots, b q) < _
  calc
    _ = (∏ q ∈ high, b q) * ∏ q ∈ rest, b q :=
      (Finset.prod_filter_mul_prod_filter_not roots pureHigh b).symm
    _ ≤ (3 * ((2 ^ 96 : ℕ) : ℚ) / (3 * ((2 ^ 96 : ℕ) : ℚ) - 8)) *
        chainCap (2 ^ 96) ^ 100 := by
      exact mul_le_mul hHighProd hRestProd
        (Finset.prod_nonneg (fun q _ =>
          zero_le_one.trans (chainCap_ge_one (hM.trans (le_max_right _ _)))))
        (hHighNonneg.trans hHighProd)
    _ < _ := by rw [mul_comm]; exact cutoff_budget

/-- In the terminal set only charged roots and low Mersenne roots are counted
individually. The other roots fall under the geometric tail. -/
theorem smooth_roots_budget (A roots : Finset ℕ) (hsub : roots ⊆ A)
    (hcost : (∑ q ∈ A, (q + 1).factorization 3) ≤ 4)
    (hpure : ∀ q ∈ roots, (q + 1).factorization 3 = 0 →
      ∃ a : ℕ, a % 2 = 1 ∧ q + 1 = 2 ^ a) :
    (∏ q ∈ roots, chainCap (max q (2 ^ 96))) < 1 + 1 / (2 : ℚ) ^ 81 := by
  classical
  let pureHigh := fun q : ℕ => 2 ^ 96 ≤ q ∧ (q + 1).factorization 3 = 0
  let low := roots.filter (fun q => q < 2 ^ 96 ∧ (q + 1).factorization 3 = 0)
  let charged := roots.filter (fun q => (q + 1).factorization 3 ≠ 0)
  have hlowCard : low.card ≤ 96 := by
    have hExp' (q : ℕ) (hq : q ∈ low) : ∃ a : ℕ, a < 96 ∧ q + 1 = 2 ^ a := by
      have ⟨hqr, hqSmall, hqZero⟩ := Finset.mem_filter.mp hq
      obtain ⟨a, haodd, ha⟩ := hpure q hqr hqZero
      refine ⟨a, ?_, ha⟩
      by_contra! hn
      have hne : a ≠ 96 := by omega
      have hp : (2 : ℕ) ^ 97 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
      have hp' : (2 : ℕ) ^ 96 < 2 ^ 97 := by norm_num
      omega
    have hExpAll (q : ℕ) : ∃ a : ℕ, q ∈ low → a < 96 ∧ q + 1 = 2 ^ a := by
      by_cases hq : q ∈ low
      · obtain ⟨a, ha⟩ := hExp' q hq
        exact ⟨a, fun _ => ha⟩
      · exact ⟨0, fun h => (hq h).elim⟩
    choose f hf using hExpAll
    rw [← Finset.card_range 96]
    apply Finset.card_le_card_of_injOn f
    · intro q hq
      exact Finset.mem_range.mpr (hf q hq).1
    · intro x hx y hy hxy
      have ex := (hf x hx).2
      have ey := (hf y hy).2
      rw [hxy, ← ey] at ex
      omega
  have hchargedCard : charged.card ≤ 4 := by
    calc
      charged.card = ∑ _q ∈ charged, 1 := by simp
      _ ≤ ∑ q ∈ charged, (q + 1).factorization 3 := by
        apply Finset.sum_le_sum
        intro q hq
        have hne := (Finset.mem_filter.mp hq).2
        omega
      _ ≤ ∑ q ∈ A, (q + 1).factorization 3 :=
        Finset.sum_le_sum_of_subset (fun _ hq => hsub (Finset.mem_filter.mp hq).1)
      _ ≤ 4 := hcost
  apply clipped_roots_budget roots pureHigh
  · have hsubset : roots.filter (fun q => ¬ pureHigh q) ⊆ low ∪ charged := by
      intro q hq
      obtain ⟨hqr, hn⟩ := Finset.mem_filter.mp hq
      apply Finset.mem_union.mpr
      by_cases hc : (q + 1).factorization 3 = 0
      · left
        apply Finset.mem_filter.mpr
        exact ⟨hqr, Nat.lt_of_not_ge (fun h => hn ⟨h, hc⟩), hc⟩
      · exact Or.inr (Finset.mem_filter.mpr ⟨hqr, hc⟩)
    calc
      _ ≤ (low ∪ charged).card := Finset.card_le_card hsubset
      _ ≤ low.card + charged.card := Finset.card_union_le _ _
      _ ≤ 100 := by omega
  · exact fun q hq => (Finset.mem_filter.mp hq).2.1
  · intro q hq
    obtain ⟨hqr, hbig, hzero⟩ := Finset.mem_filter.mp hq
    obtain ⟨a, hao, ha⟩ := hpure q hqr hzero
    refine ⟨a, ?_, hao, ha⟩
    by_contra! h
    have hp : (2 : ℕ) ^ a ≤ 2 ^ 96 := Nat.pow_le_pow_right (by decide) (by omega)
    omega

end FermatAllocation

#print axioms FermatAllocation.chainProduct_le_cap
#print axioms FermatAllocation.chainProduct_le_parent_cap
#print axioms FermatAllocation.mersenneRoots_le_tailCap
#print axioms FermatAllocation.clipped_roots_budget
#print axioms FermatAllocation.smooth_roots_budget
namespace FermatAllocation

theorem exists_selectedChild (A : Finset ℕ)
    (pr : ∀ p ∈ A, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (cl : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ A, c ∣ p+1 → c ∈ A)
    (un : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ A, ∀ q ∈ A,
      c ∣ p+1 → c ∣ q+1 → p=q) :
    ∃ g : ℕ → ℕ,
      (∀ p ∈ A, g p ∈ A → g p < p) ∧
      (∀ p ∈ A, ∀ q ∈ A, g p ∈ A → g p = g q → p=q) ∧
      (∀ p ∈ A, g p ∈ A → 2*g p ≤ p+1) ∧
      (∀ p ∈ A, g p ∈ A → g p ∣ p+1) ∧
      (∀ p ∈ A, g p ∉ A → 3 ∣ p+1 ∨
        ∃ e : ℕ, p+1=2^e ∧ 3≤e ∧ e.Prime ∧ e%2=1) := by
  classical
  let children (p : ℕ) : Prop := ∃ c ∈ A, c ∣ p+1
  let g (p : ℕ) := if h : children p then Classical.choose h else 0
  have nz : 0 ∉ A := fun h => (pr 0 h).1.ne_zero rfl
  have mem_of_has (p : ℕ) (h : children p) : g p ∈ A := by
    simpa [g, h] using (Classical.choose_spec h).1
  have dvd_of_mem (p : ℕ) (hm : g p ∈ A) : g p ∣ p+1 := by
    by_cases h : children p
    · simpa [g, h] using (Classical.choose_spec h).2
    · exact (nz (by simpa [g, h] using hm)).elim
  have grow (p : ℕ) (hp : p ∈ A) (hm : g p ∈ A) : 2*g p ≤ p+1 := by
    obtain ⟨hpp,hp2,_⟩ := pr p hp
    obtain ⟨hgp,hg2,_⟩ := pr _ hm
    have hodd := hpp.mod_two_eq_one_iff_ne_two.mpr hp2
    have h2 : 2 ∣ p+1 := by omega
    exact Nat.le_of_dvd (by omega) (((Nat.coprime_primes Nat.prime_two hgp).mpr hg2.symm
      ).mul_dvd_of_dvd_of_dvd h2 (dvd_of_mem p hm))
  refine ⟨g, ?_, ?_, grow, fun p _ => dvd_of_mem p, ?_⟩
  · intro p hp hm
    have := grow p hp hm
    have := (pr _ hm).1.two_le
    omega
  · intro p hp q hq hm heq
    obtain ⟨hgp,hg2,hg3⟩ := pr _ hm
    exact un _ hgp hg2 hg3 p hp q hq (dvd_of_mem _ hm)
      (heq ▸ dvd_of_mem q (heq ▸ hm))
  · intro p hp hb
    by_cases h3 : 3 ∣ p+1
    · exact Or.inl h3
    right
    have onlyTwo {d : ℕ} (hd : d.Prime) (hdiv : d ∣ p+1) : d = 2 := by
      by_contra hn2
      have hn3 : d ≠ 3 := fun h => h3 (h ▸ hdiv)
      exact hb (mem_of_has p ⟨d, cl d hd hn2 hn3 p hp hdiv, hdiv⟩)
    let e := (p+1).primeFactorsList.length
    have hpow : p+1=2^e := Nat.eq_prime_pow_of_unique_prime_dvd (by omega) onlyTwo
    obtain ⟨hpp,hp2,hp3⟩ := pr p hp
    have hpt := hpp.two_le
    have he : 3 ≤ e := by
      by_contra! h
      have hsmall : 2^e ≤ (2:ℕ)^2 := Nat.pow_le_pow_right (by decide) (by omega)
      have hfour : (2:ℕ)^2 = 4 := by decide
      omega
    have hm : 2^e-1 = p := by omega
    have hprime := (Nat.prime_of_pow_sub_one_prime (by omega : e≠1) (hm ▸ hpp)).2
    exact ⟨e,hpow,he,hprime,hprime.mod_two_eq_one_iff_ne_two.mpr (by omega)⟩

end FermatAllocation

#print axioms FermatAllocation.exists_selectedChild

open scoped BigOperators
namespace FermatAllocation

theorem ordinary_dvd_succ_lt {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : p ∣ q+1) : p < q := by
  have hpodd := hp.eq_two_or_odd.resolve_left hp2
  have hqodd := hq.eq_two_or_odd.resolve_left hq2
  have h := Nat.le_of_dvd (Nat.succ_pos q) hd
  have hneq : p ≠ q + 1 := by omega
  have hneq' : p ≠ q := by
    intro he
    subst q
    exact hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_iff_right (dvd_refl p)).mpr hd))
  omega

theorem filter_closed (A : Finset ℕ) (D : ℕ)
    (hp : ∀ q ∈ A, q.Prime ∧ q ≠ 2)
    (hcl : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ A, p ∣ q+1 → p ∈ A) :
    ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ A.filter (· < D),
      p ∣ q+1 → p ∈ A.filter (· < D) := by
  intro p hpp hp2 hp3 q hq hd
  obtain ⟨hqa, hqd⟩ := Finset.mem_filter.mp hq
  exact Finset.mem_filter.mpr ⟨hcl p hpp hp2 hp3 q hqa hd,
    (ordinary_dvd_succ_lt hpp hp2 (hp q hqa).1 (hp q hqa).2 hd).trans hqd⟩


end FermatAllocation
namespace FermatAllocation

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (B_step one_add_le_B)

private theorem abundanceFactor_ge_one (x : ℕ) : 1 ≤ abundanceFactor x := by
  unfold abundanceFactor
  exact le_add_of_nonneg_right (by positivity)

/-- The loss on dropping all support at or beyond the dyadic cutoff. The
terminal classification and the chosen downward edges are the structural inputs. -/
theorem truncation_mass_of_edges (A : Finset ℕ) (g : ℕ → ℕ)
    (hmin : ∀ q ∈ A, 2 ≤ q)
    (hlt : ∀ q ∈ A, g q ∈ A → g q < q)
    (hinj : ∀ q ∈ A, ∀ q' ∈ A, g q ∈ A → g q = g q' → q = q')
    (hstep : ∀ q ∈ A, g q ∈ A → 2 * g q ≤ q + 1)
    (hcost : (∑ q ∈ A, (q + 1).factorization 3) ≤ 4)
    (hpure : ∀ q ∈ A, g q ∉ A → (q + 1).factorization 3 = 0 →
      ∃ a : ℕ, a % 2 = 1 ∧ q + 1 = 2 ^ a)
    (hmass : (∏ q ∈ A, abundanceFactor q) < 243 / 128) :
    let P := A.filter (fun q => q < 2 ^ 96)
    (∏ q ∈ P, abundanceFactor q) ≤ (∏ q ∈ A, abundanceFactor q) ∧
      (∏ q ∈ A, abundanceFactor q) - (∏ q ∈ P, abundanceFactor q) < 1 / (2 : ℚ) ^ 80 := by
  classical
  let M : ℕ := 2 ^ 96
  let P := A.filter (fun q => q < M)
  let w : ℕ → ℚ := fun q => if q < M then 1 else abundanceFactor q
  let β : ℕ → ℚ := fun q => chainCap (max q M)
  let roots := A.filter (fun q => g q ∉ A)
  have hM : 2 ≤ M := by norm_num [M]
  have hweighted := Fermat0919.weighted_path_bound g w β A hlt hinj
    (fun q _ => by
      by_cases h : q < M
      · simp [w, h]
      · simpa [w, h] using zero_le_one.trans (abundanceFactor_ge_one q))
    (fun q hq => by
      by_cases h : q < M
      · simpa [w, β, h, max_eq_right h.le] using chainCap_ge_one hM
      · dsimp [w, β]
        rw [if_neg h, max_eq_left (Nat.le_of_not_gt h)]
        exact one_add_le_B (hmin q hq))
    (fun q hq hchild => by
      by_cases h : g q < M
      · have hb := chainCap_antitone hM (le_max_right q M)
        simpa [w, β, h, max_eq_right h.le] using hb
      · have hMq := (Nat.le_of_not_gt h).trans (hlt q hq hchild).le
        dsimp [w, β]
        rw [if_neg h, max_eq_left (Nat.le_of_not_gt h), max_eq_left hMq]
        exact B_step (hmin _ hchild) (hstep q hq hchild))
  have hbound : (∏ q ∈ A, w q) < 1 + 1 / (2 : ℚ) ^ 81 := by
    apply hweighted.trans_lt
    exact smooth_roots_budget A roots (fun _ h => (Finset.mem_filter.mp h).1) hcost
      (fun q hq => hpure q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2)
  have hwEq : (∏ q ∈ A, w q) = ∏ q ∈ A.filter (fun q => ¬q < M), abundanceFactor q := by
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro q _
    by_cases h : q < M <;> simp [w, h]
  have hprod : (∏ q ∈ A, abundanceFactor q) =
      (∏ q ∈ P, abundanceFactor q) * ∏ q ∈ A, w q := by
    rw [hwEq]
    exact (Finset.prod_filter_mul_prod_filter_not A (fun q => q < M) abundanceFactor).symm
  have hmono : (∏ q ∈ P, abundanceFactor q) ≤ (∏ q ∈ A, abundanceFactor q) :=
    Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
      (fun q _ => zero_le_one.trans (abundanceFactor_ge_one q))
      (fun q _ _ => abundanceFactor_ge_one q)
  have hPnonneg : (0 : ℚ) ≤ ∏ q ∈ P, abundanceFactor q :=
    Finset.prod_nonneg (fun q _ => zero_le_one.trans (abundanceFactor_ge_one q))
  have hPsmall : (∏ q ∈ P, abundanceFactor q) < 2 := by
    exact hmono.trans_lt (hmass.trans (by norm_num))
  refine ⟨hmono, ?_⟩
  change (∏ q ∈ A, abundanceFactor q) - (∏ q ∈ P, abundanceFactor q) < _
  have hle := mul_le_mul_of_nonneg_left hbound.le hPnonneg
  have hscale := mul_lt_mul_of_pos_right hPsmall (by positivity : 0 < 1 / (2 : ℚ) ^ 81)
  rw [hprod]
  norm_num at hle hscale ⊢
  linarith

end FermatAllocation

#print axioms FermatAllocation.truncation_mass_of_edges
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R3

/-- Truncate a support below the target with loss less than the original window width. -/
def H1 : Prop :=
  let mass := fun A : Finset ℕ => ∏ q ∈ A, (1+1/(q:ℚ))
  let admissible := fun A : Finset ℕ =>
    (∀ q ∈ A, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ A, p ∣ q+1 → p ∈ A) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ A, ∀ q' ∈ A,
      p ∣ q+1 → p ∣ q'+1 → q = q') ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ A, ¬p*p ∣ q+1) ∧
    (∑ q ∈ A, (q+1).factorization 3) ≤ 4
  ∀ A : Finset ℕ, admissible A → mass A < 243/128 →
    ∃ P : Finset ℕ, P ⊆ A ∧ admissible P ∧
      (∀ q ∈ P, q < 2^96) ∧ mass P ≤ mass A ∧ mass A - mass P < 1/2^80


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R3

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R3

open scoped BigOperators

theorem truncation : H1 := by
  intro A hA hMass
  obtain ⟨pr, cl, uniq, sq, cost⟩ := hA
  let P := A.filter (fun q => q < 2 ^ 96)
  have hsub : P ⊆ A := Finset.filter_subset _ _
  obtain ⟨g, hlt, hinj, hstep, _, hterminal⟩ :=
    FermatAllocation.exists_selectedChild A pr cl uniq
  have hpure (q : ℕ) (hq : q ∈ A) (hg : g q ∉ A)
      (hz : (q + 1).factorization 3 = 0) : ∃ e : ℕ, e % 2 = 1 ∧ q + 1 = 2 ^ e := by
    rcases hterminal q hq hg with hd | ⟨e, he, _, _, ho⟩
    · have hf : 0 < (q + 1).factorization 3 :=
        Nat.Prime.factorization_pos_of_dvd Nat.prime_three (Nat.succ_ne_zero q) hd
      exact (hf.ne' hz).elim
    · exact ⟨e, ho, he⟩
  obtain ⟨hle, hgap⟩ :=
    FermatAllocation.truncation_mass_of_edges A g (fun q hq => (pr q hq).1.two_le)
      hlt hinj hstep cost hpure hMass
  have hclP := FermatAllocation.filter_closed A (2 ^ 96)
    (fun q hq => ⟨(pr q hq).1, (pr q hq).2.1⟩) cl
  refine ⟨P, hsub, ⟨fun q hq => pr q (hsub hq), hclP, ?_, ?_, ?_⟩, ?_, hle, hgap⟩
  · intro p pp p2 p3 q hq q' hq' d d'
    exact uniq p pp p2 p3 q (hsub hq) q' (hsub hq') d d'
  · intro p pp p2 p3 q hq
    exact sq p pp p2 p3 q (hsub hq)
  · exact (Finset.sum_le_sum_of_subset hsub).trans cost
  · intro q hq
    exact (Finset.mem_filter.mp hq).2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R3

#print axioms OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R3.truncation
