/-!
Research checkpoint only. This source has not yet been checked by Lean or the official Left to Solve checker.
It is not an upstream submission.
Contributors: gpt-6.2-sol, gpt-6.2-astra.
-/

import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1

namespace Erdos1052H3Research

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.Erdos1052C17

/-- In the {6007, 13313} kernel, the companion seed prime 39937 is simple and
its successor forces 1051 to divide the unitary perfect number. -/
theorem obstruction_39937 {n t : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hkernel : S = {6007, 13313})
    (ha : padicValNat 2 n = 3328 * (2 * t + 1))
    (hseed : 13313 ∣ 2 ^ padicValNat 2 n + 1)
    (h1051 : ¬ 1051 ∣ n) : False := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  have h64 : 64 ∣ padicValNat 2 n := by omega
  obtain ⟨K, K', P, hP, hK, -, -, E, hmem⟩ := setup7 h hS h2
  obtain ⟨S1, S5, -, -, -, -, -, -⟩ := facts hP hK E
  have h39937_seed : 39937 ∣ 2 ^ padicValNat 2 n + 1 :=
    class_root (q := 39937) (o := 104) (t := 52) h64 hseed (by decide) (by decide) rfl
      (by norm_num) (by decide)
  have h39937_kernel : 39937 ∉ S := by rw [hkernel]; decide
  have h1051_kernel : 1051 ∉ S := by rw [hkernel]; decide
  have h39937_simple := S5 39937 (by norm_num) (by norm_num) h39937_kernel h39937_seed
  have h1051_simple :=
    S1 1051 (by norm_num) (by norm_num) h1051_kernel 39937 h39937_simple (by norm_num)
  exact h1051 ((hmem 1051).mp h1051_simple).2.2.1

end Erdos1052H3Research
