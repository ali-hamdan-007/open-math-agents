import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Next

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
namespace FermatEnum

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (B_step one_add_le_B)

/-- Choose an unknown ordinary factor of each unknown prime whenever possible.
The selected paths bound the remaining abundance by caps at precisely those
unknown primes whose ordinary factors are already known. -/
theorem remaining_product_le_bottoms (S K : Finset ℕ)
    (hprime : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (hclosed : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ S, p ∣ q + 1 → p ∈ S)
    (huniq : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ S, ∀ q' ∈ S,
      p ∣ q + 1 → p ∣ q' + 1 → q = q') :
    ∃ roots : Finset ℕ, roots ⊆ S \ K ∧
      (∀ q ∈ S \ K, q ∈ roots ↔ ordinaryFactors (q + 1) ⊆ K) ∧
      (∏ q ∈ S \ K, (1 + 1 / (q : ℚ))) ≤
        ∏ q ∈ roots, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
  classical
  let A := S \ K
  let children (q : ℕ) : Prop := ∃ p ∈ A, p ∣ q + 1
  let g (q : ℕ) := if h : children q then Classical.choose h else 0
  have hAS : A ⊆ S := fun _ h => (Finset.mem_sdiff.mp h).1
  have hzero : 0 ∉ A := fun h => (hprime 0 (hAS h)).1.ne_zero rfl
  have hselect (q : ℕ) : g q ∈ A ↔ children q := by
    by_cases h : children q
    · exact ⟨fun _ => h, fun _ => by simpa [g, h] using (Classical.choose_spec h).1⟩
    · simpa [g, h] using hzero
  have hdvd (q : ℕ) (hq : g q ∈ A) : g q ∣ q + 1 := by
    have h := (hselect q).mp hq
    simpa [g, h] using (Classical.choose_spec h).2
  have hdouble (q : ℕ) (hq : q ∈ A) (hc : g q ∈ A) : 2 * g q ≤ q + 1 := by
    obtain ⟨hqp, hq2, _⟩ := hprime q (hAS hq)
    obtain ⟨hcp, hc2, _⟩ := hprime _ (hAS hc)
    have hodd := hqp.mod_two_eq_one_iff_ne_two.mpr hq2
    have h2 : 2 ∣ q + 1 := by omega
    have hcop := (Nat.coprime_primes Nat.prime_two hcp).mpr hc2.symm
    exact Nat.le_of_dvd (Nat.succ_pos q) (hcop.mul_dvd_of_dvd_of_dvd h2 (hdvd q hc))
  let roots := A.filter (fun q => g q ∉ A)
  refine ⟨roots, Finset.filter_subset _ _, ?_, ?_⟩
  · intro q hq
    constructor
    · intro hr p hp
      obtain ⟨hpp, hpd, _, hp2, hp3⟩ := mem_ordinaryFactors.mp hp
      have hpS := hclosed p hpp hp2 hp3 q (hAS hq) hpd
      by_contra hpk
      exact (Finset.mem_filter.mp hr).2
        ((hselect q).mpr ⟨p, Finset.mem_sdiff.mpr ⟨hpS, hpk⟩, hpd⟩)
    · intro hknown
      apply Finset.mem_filter.mpr
      refine ⟨hq, ?_⟩
      intro hgc
      obtain ⟨hgp, hg2, hg3⟩ := hprime _ (hAS hgc)
      have hm : g q ∈ ordinaryFactors (q + 1) :=
        mem_ordinaryFactors.mpr ⟨hgp, hdvd q hgc, Nat.succ_ne_zero q, hg2, hg3⟩
      exact (Finset.mem_sdiff.mp hgc).2 (hknown hm)
  · apply Fermat0919.weighted_path_bound g _ _ A
    · intro q hq hc
      have hge := hdouble q hq hc
      have htwo := (hprime _ (hAS hc)).1.two_le
      omega
    · intro q hq q' hq' hc he
      obtain ⟨hgp, hg2, hg3⟩ := hprime _ (hAS hc)
      have hc' : g q' ∈ A := he ▸ hc
      exact huniq _ hgp hg2 hg3 _ (hAS hq) _ (hAS hq') (hdvd q hc)
        (he ▸ hdvd q' hc')
    · intro q _
      positivity
    · intro q hq
      exact one_add_le_B (hprime q (hAS hq)).1.two_le
    · intro q hq hc
      exact B_step (hprime _ (hAS hc)).1.two_le (hdouble q hq hc)

end FermatEnum

#print axioms FermatEnum.remaining_product_le_bottoms
