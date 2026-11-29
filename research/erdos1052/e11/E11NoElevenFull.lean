import E11NoElevenModFour
import E11FiniteWeights
import E11ThreeBudget
import E11TreePositive

/-! The exponent-eleven branch without 11, using the complete 3-adic budget. -/

namespace Erdos1052E11

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3
  (setup3 leaf3_tight_bound prod_subset_one_le)
open Erdos1052E11.FiniteWeights
open Erdos1052E11.ThreeBudget
open scoped BigOperators

private theorem one_le_weight (q : ℕ) : 1 ≤ weight q := by
  unfold weight
  split_ifs <;> norm_num

private theorem leaf_product_le_displayed {R S : Finset ℕ} {β : ℕ → ℚ}
    (hS : S ⊆ R) (h11 : 11 ∉ R) (h17 : 17 ∉ R)
    (hβ : ∀ q ∈ S, q.Prime ∧ 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hform : ∀ q ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 3 ^ j)
    (hweight : ∀ q ∈ displayed, β q = weight q) :
    (∏ q ∈ S, β q) ≤ positiveTail * ∏ q ∈ displayed.filter (fun q => q ∈ R), weight q := by
  let M := displayed.filter (fun q => q ∈ R)
  let w := fun q => if q ∈ M then weight q else 1
  have hw : ∀ q, 1 ≤ w q := by
    intro q
    by_cases hq : q ∈ M
    · simpa [w, hq] using one_le_weight q
    · simp [w, hq]
  have hqw : ∀ q ∈ S, q ∈ displayed → β q ≤ w q := by
    intro q hq hd
    have hqM : q ∈ M := Finset.mem_filter.mpr ⟨hd, hS hq⟩
    simp [w, hqM, hweight q hd]
  have hZ := leaf3_tight_bound S β (w 5) 1 (w 23) (w 47) (w 191) (w 383)
    1 (w 71) (w 53) (w 107) (w 431) (w 647)
    (fun q hq => (hβ q hq).1) (fun q hq => (hβ q hq).2) hform
    (fun hq => hqw 5 hq (by decide))
    (fun hq => (h11 (hS hq)).elim)
    (fun hq => hqw 23 hq (by decide))
    (fun hq => hqw 47 hq (by decide))
    (fun hq => hqw 191 hq (by decide))
    (fun hq => hqw 383 hq (by decide))
    (fun hq => (h17 (hS hq)).elim)
    (fun hq => hqw 71 hq (by decide))
    (fun hq => hqw 53 hq (by decide))
    (fun hq => hqw 107 hq (by decide))
    (fun hq => hqw 431 hq (by decide))
    (fun hq => hqw 647 hq (by decide))
    ⟨hw 5, le_rfl, hw 23, hw 47, hw 191, hw 383, le_rfl, hw 71, hw 53, hw 107, hw 431, hw 647⟩
  have hprod :
      ∏ q ∈ displayed.filter (fun q => q ∈ R), weight q = ∏ q ∈ displayed, w q := by
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro q hq
    by_cases hR : q ∈ R <;> simp [w, M, hq, hR]
  refine hZ.trans_eq ?_
  rw [hprod]
  simp [displayed, positiveTail]
  ring

/-- The full no-11 branch of the live exponent-eleven target has `a ≤ 19`. -/
theorem noEleven {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11) (h11 : ¬ 11 ∣ n) (h5n : 5 ∣ n) (h23n : 23 ∣ n) :
    padicValNat 2 n ≤ 19 := by
  classical
  by_contra h19
  set a := padicValNat 2 n
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  have ha20 : 20 ≤ a := by omega
  obtain ⟨hP, h3P, E⟩ := setup3 h hS
  rw [he] at E
  obtain ⟨hFP, hFcl⟩ := fixedSix_closed hP E
  have hmem : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ n → q ∈ P := by
    intro q hq hq2 hq3 hqd
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqd, h.2.ne'⟩⟩, by simpa using hq3⟩
  have h5P : 5 ∈ P := hmem 5 (by norm_num) (by decide) (by decide) h5n
  have h23P : 23 ∈ P := hmem 23 (by norm_num) (by decide) (by decide) h23n
  have h11P : 11 ∉ P := by
    intro h11p
    exact h11 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h11p).1))
  have hbase : (((1 + 3 ^ 11) * ∏ p ∈ fixedSix, (p + 1) : ℕ) : ℚ) /
      ((3 ^ 11 * ∏ p ∈ fixedSix, p : ℕ) : ℚ) ≤ (16384 / 10935) * (5 / 6) := by
    simp [fixedSix]
    norm_num
  obtain ⟨S, β, hSR, hβ, hform, hS3, hwt, hmain⟩ :=
    tree_positive_leaves ha20 hP hFP h3P hFcl (by simp [fixedSix]) E hbase
  have hTotal : ∑ p ∈ P, (p + 1).factorization 3 ≤ 11 :=
    three_budget (fun p hp => (hP p hp).1) h3P E
  have hSixCost : 3 ≤ ∑ p ∈ fixedSix, (p + 1).factorization 3 := by decide +kernel
  have hResidual := residual_three_budget hFP hTotal hSixCost
  let R := P \ fixedSix
  let M := displayed.filter (fun q => q ∈ R)
  have hMsub : M ⊆ displayed := Finset.filter_subset _ _
  have hMR : M ⊆ R := fun q hq => (Finset.mem_filter.mp hq).2
  have h5R : 5 ∈ R := Finset.mem_sdiff.mpr ⟨h5P, by decide⟩
  have h5M : 5 ∈ M := Finset.mem_filter.mpr ⟨by decide, h5R⟩
  have h11R : 11 ∉ R := fun hq => h11P (Finset.mem_sdiff.mp hq).1
  have h17R : 17 ∉ R := fun hq => (Finset.mem_sdiff.mp hq).2 (by decide)
  have hMCost : ∑ q ∈ M, cost q ≤ 8 := by
    calc
      _ = ∑ q ∈ M, (q + 1).factorization 3 :=
        Finset.sum_congr rfl fun q hq => cost_eq_factorization q (hMsub hq)
      _ ≤ ∑ q ∈ R, (q + 1).factorization 3 :=
        Finset.sum_le_sum_of_subset_of_nonneg hMR (fun q _ _ => Nat.zero_le _)
      _ ≤ 8 := hResidual
  have hK0 : 0 ≤ coreAndMersenne := by unfold coreAndMersenne; positivity
  have hMweight : 2 ≤ coreAndMersenne * positiveTail * ∏ q ∈ M, weight q := by
    have hz := leaf_product_le_displayed hSR h11R h17R hβ hform hwt
    have h := hmain.trans (mul_le_mul_of_nonneg_left hz hK0)
    rw [← mul_assoc] at h
    exact h
  obtain ⟨h47, h53, h71⟩ := force_displayed hMsub h5M hMCost hMweight
  let Q : Finset ℕ := {5, 23, 47, 53, 71}
  have hQR : Q ⊆ R := by
    intro q hq
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact h5R
    · exact Finset.mem_sdiff.mpr ⟨h23P, by decide⟩
    · exact hMR h47
    · exact hMR h53
    · exact hMR h71
  have hQP : Q ⊆ P := fun q hq => (Finset.mem_sdiff.mp (hQR hq)).1
  have hPaid : 11 ≤ ∑ q ∈ fixedSix ∪ Q, (q + 1).factorization 3 := by decide +kernel
  have hNoOther := no_other_positive_sources (Finset.union_subset hFP hQP) hTotal hPaid
  have hSQ : S ⊆ Q := by
    intro q hq
    by_contra hqQ
    have hqR := Finset.mem_sdiff.mp (hSR hq)
    have hqNo : q ∈ P \ (fixedSix ∪ Q) :=
      Finset.mem_sdiff.mpr ⟨hqR.1, by simpa using And.intro hqR.2 hqQ⟩
    exact hNoOther q hqNo (hS3 q hq)
  have hQsub : Q ⊆ displayed := by decide
  have hprod : ∏ q ∈ S, β q = ∏ q ∈ S, weight q :=
    Finset.prod_congr rfl fun q hq => hwt q (hQsub (hSQ hq))
  rw [hprod] at hmain
  have hle := prod_subset_one_le (f := weight) hSQ
    (fun q _ => zero_le_one.trans (one_le_weight q)) (fun q _ => one_le_weight q)
  exact (not_lt_of_ge (hmain.trans (mul_le_mul_of_nonneg_left hle hK0))) final_weight_lt_two

end Erdos1052E11

#print axioms Erdos1052E11.noEleven
