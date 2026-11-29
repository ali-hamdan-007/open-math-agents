import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3

/-! The exponent-eleven branch with 11 absent and the binary exponent two modulo four. -/

namespace Erdos1052E11

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3
  (setup3 tpd z3_tree_kill)

open scoped BigOperators

def fixedSix : Finset ℕ := {7, 17, 67, 83, 331, 661}

theorem fixedSix_closed {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    fixedSix ⊆ P ∧ ∀ q ∈ P \ fixedSix, ∀ c ∈ fixedSix, ¬ c ∣ q + 1 := by
  obtain ⟨S1, -, S3, -, -, -, S7, S8⟩ := facts hP (prime_dvd_prime_pow Nat.prime_three) E
  have h67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (by decide) 67 h67 (by norm_num)
  have h331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (by decide) 661 h661 (by norm_num)
  have h83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (by decide) 331 h331 (by norm_num)
  have h7 : 7 ∈ P := S1 7 (by norm_num) (by norm_num) (by decide) 83 h83 (by norm_num)
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [fixedSix, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro q hq c hc hd
    obtain ⟨hqP, hqF⟩ := Finset.mem_sdiff.mp hq
    simp only [fixedSix, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · have he := S3 7 (by norm_num) (by norm_num) (by decide) q hqP 83 h83 hd (by norm_num)
      exact hqF (by simp [fixedSix, he])
    · have he := S3 17 (by norm_num) (by norm_num) (by decide) q hqP 67 h67 hd (by norm_num)
      exact hqF (by simp [fixedSix, he])
    · exact S8 67 (by norm_num) (by norm_num) (by decide) (by norm_num) q hqP hd
    · have he := S3 83 (by norm_num) (by norm_num) (by decide) q hqP 331 h331 hd (by norm_num)
      exact hqF (by simp [fixedSix, he])
    · have he := S3 331 (by norm_num) (by norm_num) (by decide) q hqP 661 h661 hd (by norm_num)
      exact hqF (by simp [fixedSix, he])
    · exact S8 661 (by norm_num) (by norm_num) (by decide) (by norm_num) q hqP hd

/-- With unique repeated odd prime 3 of exponent 11, the no-11 and mod-four case has `a ≤ 19`. -/
theorem noEleven_modFour_eqTwo {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11) (h11 : ¬ 11 ∣ n)
    (ha : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 19 := by
  classical
  by_contra h19
  set a := padicValNat 2 n
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  have ha20 : 20 ≤ a := by omega
  obtain ⟨hP, h3P, E⟩ := setup3 h hS
  rw [he] at E
  obtain ⟨hFP, hFcl⟩ := fixedSix_closed hP E
  obtain ⟨-, S2, -, S4, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow Nat.prime_three) E
  have hseed : 5 ∣ 2 ^ a + 1 :=
    (by norm_num : (5 : ℕ) ∣ 2 ^ 2 + 1).trans (tpd (d := 2) ha)
  have h5P : 5 ∈ P := S2 5 (by norm_num) (by decide) (by decide) hseed
  let F := insert 5 fixedSix
  have hFsub : F ⊆ P := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact h5P
    · exact hFP hp
  have hFclosed : ∀ q ∈ P \ F, ∀ c ∈ F, ¬ c ∣ q + 1 := by
    intro q hq c hc
    obtain ⟨hqP, hqF⟩ := Finset.mem_sdiff.mp hq
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact S4 5 (by norm_num) (by decide) (by decide) hseed q hqP
    · exact hFcl q (Finset.mem_sdiff.mpr ⟨hqP, fun hq6 => hqF (Finset.mem_insert_of_mem hq6)⟩) c hc
  have h11P : 11 ∉ P := by
    intro h11p
    exact h11 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h11p).1))
  have hbase :
      (((1 + 3 ^ 11) * ∏ p ∈ F, (p + 1) : ℕ) : ℚ) /
        ((3 ^ 11 * ∏ p ∈ F, p : ℕ) : ℚ) ≤ 16384 / 10935 := by
    simp [F, fixedSix]
    norm_num
  exact z3_tree_kill ha20 hP hFsub h3P hFclosed (by simp [F, fixedSix]) E hbase (by norm_num)
    True True True False False False False False
    (fun _ hp => (Finset.mem_sdiff.mp hp).2 (by simp [F]))
    (fun _ hp => h11P (Finset.mem_sdiff.mp hp).1)
    (fun _ hp => (Finset.mem_sdiff.mp hp).2 (by simp [F, fixedSix]))
    False.elim False.elim False.elim False.elim False.elim
    1 1 1
    ((24 / 23) * ((138 / 137) * (548 / 546)))
    ((32 / 31) * ((62 / 61) * (488 / 486)))
    ((48 / 47) * ((282 / 281) * (1124 / 1122)))
    ((54 / 53) * ((212 / 211) * (422 / 420)))
    ((72 / 71) * (284 / 282))
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by norm_num)

end Erdos1052E11

#print axioms Erdos1052E11.noEleven_modFour_eqTwo
