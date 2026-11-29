import Mathlib.NumberTheory.Fermat
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
open Finset
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
theorem S_mem {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem S_sq {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ (m + 1) * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

theorem facts {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ 2 ^ m + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * ((2 ^ m + 1) * ∏ p ∈ P, (p + 1)) = (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      (2 ^ m + 1)
    rwa [← mul_assoc] at h

theorem prime_dvd_prime_pow {z e : ℕ} (hz : z.Prime) :
    ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) :=
  fun _ hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp
    (hc.dvd_of_dvd_pow hd))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
def H1 : Prop :=
  ∃B : ℕ, ∀t : ℕ, ∀Q : Finset ℕ, 512≤t →
    (∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3) → 23∉Q → 137∉Q → 547∉Q →
    let F:=2^(2^t)+1
    F*256*(∏q∈Q,(q+1))=2^(2^t+1)*243*(∏q∈Q,q) →
    (∃r∈Q, ∃s∈Q, r≠s ∧ r∣F ∧ s∣F ∧ 2^(t+2)∣r-1 ∧ 2^(t+2)∣s-1 ∧ r%3=2) → t≤B

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1


open scoped BigOperators

namespace FermatAllocation

theorem erased_window (t : ℕ) (Q : Finset ℕ) (ht : 512 ≤ t)
    (hprime : ∀ q ∈ Q, q.Prime) (r s : ℕ) (hr : r ∈ Q) (hs : s ∈ Q)
    (hrs : r ≠ s) (hdr : 2^(t+2) ∣ r-1) (hds : 2^(t+2) ∣ s-1)
    (hbal : (2^(2^t)+1)*256*(∏ q ∈ Q, (q+1)) =
      2^(2^t+1)*243*(∏ q ∈ Q, q)) :
    (243/128 : ℚ) - 1/2^80 < (∏ q ∈ (Q.erase r).erase s, (1+1/(q:ℚ))) ∧
    (∏ q ∈ (Q.erase r).erase s, (1+1/(q:ℚ))) < (243/128 : ℚ) := by
  classical
  let A := (Q.erase r).erase s
  let f : ℕ → ℚ := fun q => 1+1/(q:ℚ)
  let W : ℚ := ∏ q ∈ A, f q
  let N : ℚ := 2^(2^t)
  have hN : 0 < N := by dsimp [N]; positivity
  have hr0 : 0 < (r : ℚ) := by exact_mod_cast (hprime r hr).pos
  have hs0 : 0 < (s : ℚ) := by exact_mod_cast (hprime s hs).pos
  have hsr : s ∈ Q.erase r := Finset.mem_erase.mpr ⟨hrs.symm, hs⟩
  have hprod : (∏ q ∈ Q, f q) = f r * (f s * W) := by
    rw [← Finset.mul_prod_erase _ _ hr, ← Finset.mul_prod_erase _ _ hsr]
  have hQ0 : (∏ q ∈ Q, (q : ℚ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro q hq
    exact_mod_cast (hprime q hq).ne_zero
  have hQf : (∏ q ∈ Q, ((q:ℚ) + 1)) = (∏ q ∈ Q, (q : ℚ)) * (∏ q ∈ Q, f q) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro q hq
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (hprime q hq).ne_zero
    dsimp [f]
    field_simp
  have hbal' : (N+1)*256*(∏ q ∈ Q, ((q:ℚ)+1)) =
      (2*N)*243*(∏ q ∈ Q, (q:ℚ)) := by
    have H := congrArg (fun n : ℕ => (n : ℚ)) hbal
    push_cast at H
    simpa only [N, pow_succ' (2 : ℚ)] using H
  have heq : W * ((1+1/N)*f r*f s) = (243/128 : ℚ) := by
    rw [hQf, hprod] at hbal'
    have H : (N+1)*256*(f r*(f s*W)) = 2*N*243 := by
      apply mul_right_cancel₀ hQ0
      linear_combination hbal'
    have hcalc : (1 + 1/N) * N = N + 1 := by
      field_simp [ne_of_gt hN]
    apply mul_right_cancel₀ (ne_of_gt hN)
    calc
      W * ((1 + 1/N) * f r * f s) * N = W * f r * f s * ((1+1/N)*N) := by ring
      _ = (243/128 : ℚ) * N := by
        rw [hcalc]
        linear_combination H / 256
  have hW0 : 0 < W := by
    apply Finset.prod_pos
    intro q hq
    have hqa : q ∈ Q := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq)
    have hq0 : 0 < (q : ℚ) := by exact_mod_cast (hprime q hqa).pos
    dsimp [f]
    positivity
  have afterRoot (a : ℕ) (ha : a.Prime) (hd : 2^(t+2) ∣ a-1) : 2^100 ≤ a := by
    have hp : 2^100 ≤ (2:ℕ)^(t+2) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hdiv := Nat.le_of_dvd (show 0 < a-1 by have := ha.two_le; omega) hd
    omega
  have hrL : (2:ℚ)^100 ≤ r := by exact_mod_cast afterRoot r (hprime r hr) hdr
  have hsL : (2:ℚ)^100 ≤ s := by exact_mod_cast afterRoot s (hprime s hs) hds
  have hNL : (2:ℚ)^100 ≤ N := by
    have H : (100:ℕ) ≤ 2^t :=
      le_trans (by decide : 100 ≤ 2^10) (Nat.pow_le_pow_right (by decide) (by omega))
    exact pow_le_pow_right₀ (by norm_num) H
  have invBound (x : ℚ) (hx : (2:ℚ)^100 ≤ x) : 1+1/x ≤ 1+1/(2:ℚ)^100 := by
    gcongr
  have factorsLow (x : ℚ) (hx : 0 < x) : 1 < 1+1/x := by
    linarith [one_div_pos.mpr hx]
  have hfacLow : 1 < (1+1/N)*f r*f s := by
    dsimp [f]
    have hM := one_lt_mul_of_le_of_lt (le_of_lt (factorsLow N hN)) (factorsLow r hr0)
    exact one_lt_mul_of_le_of_lt (le_of_lt hM) (factorsLow s hs0)
  have hfacUp : (1+1/N)*f r*f s ≤ (1+1/(2:ℚ)^100)^3 := by
    rw [pow_succ, pow_two]
    dsimp [f]
    gcongr
  change (243/128 : ℚ) - 1/2^80 < W ∧ W < _
  constructor
  · by_contra! H
    have hmul := mul_le_mul H hfacUp (le_of_lt hfacLow |>.trans' (by norm_num)) (by norm_num : (0:ℚ) ≤ 243/128 - 1/2^80)
    rw [heq] at hmul
    norm_num at hmul
  · calc
      W = W * 1 := (mul_one _).symm
      _ < W * ((1+1/N)*f r*f s) := mul_lt_mul_of_pos_left hfacLow hW0
      _ = _ := heq

end FermatAllocation

open scoped BigOperators

namespace FermatAllocation

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)

theorem erased_structure (t : ℕ) (Q : Finset ℕ) (_ht : 512 ≤ t)
    (hprime : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (r s : ℕ) (hr : r ∈ Q) (_hs : s ∈ Q)
    (hdr : r ∣ 2^(2^t)+1) (hds : s ∣ 2^(2^t)+1) (hr3 : r % 3 = 2)
    (hbal : (2^(2^t)+1)*256*(∏ q ∈ Q, (q+1)) =
      2^(2^t+1)*243*(∏ q ∈ Q, q)) :
    let A := (Q.erase r).erase s
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ A, p ∣ q+1 → p ∈ A) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ A, ∀ q' ∈ A,
      p ∣ q+1 → p ∣ q'+1 → q = q') ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ A, ¬p*p ∣ q+1) ∧
    (∑ q ∈ A, (q+1).factorization 3) ≤ 4 := by
  classical
  intro A
  have haQ : A ⊆ Q := fun _ h => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)
  have hn3 (p : ℕ) (h : p ≠ 3) : p ∉ ({3} : Finset ℕ) := by simpa using h
  obtain ⟨cl, _, uniq, hsupplier, _, hsq, _, _⟩ :=
    facts (fun p hp => ⟨(hprime p hp).1, (hprime p hp).2.1⟩)
      (prime_dvd_prime_pow (e:=5) Nat.prime_three) hbal
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp hp2 hp3 q hq hd
    have hqr : p ≠ r := by
      intro h
      subst p
      exact hsupplier r hp hp2 (hn3 r hp3) hdr q (haQ hq) hd
    have hqs : p ≠ s := by
      intro h
      subst p
      exact hsupplier s hp hp2 (hn3 s hp3) hds q (haQ hq) hd
    exact Finset.mem_erase.mpr ⟨hqs, Finset.mem_erase.mpr
      ⟨hqr, cl p hp hp2 (hn3 p hp3) q (haQ hq) hd⟩⟩
  · intro p hp hp2 hp3 q hq q' hq'
    exact uniq p hp hp2 (hn3 p hp3) q (haQ hq) q' (haQ hq')
  · intro p hp hp2 hp3 q hq
    exact hsq p hp hp2 (hn3 p hp3) q (haQ hq)
  · let F : ℕ := 2^(2^t)+1
    let M : ℕ := 2^(2^t+1)
    have hF0 : F ≠ 0 := by dsimp [F]; positivity
    have hM0 : M ≠ 0 := by dsimp [M]; positivity
    have hS0 : (∏ q ∈ Q, (q + 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun _ _ => Nat.succ_ne_zero _)
    have hP0 : (∏ q ∈ Q, q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun q hq => (hprime q hq).1.ne_zero)
    have hEq := congrArg (fun n : ℕ => n.factorization 3) hbal
    change (F*256*(∏ q ∈ Q, (q+1))).factorization 3 =
      (M*243*(∏ q ∈ Q, q)).factorization 3 at hEq
    have h256 : (256 : ℕ) ≠ 0 := by decide
    have h2430 : (243 : ℕ) ≠ 0 := by decide
    rw [Nat.factorization_mul (mul_ne_zero hF0 h256) hS0,
      Nat.factorization_mul hF0 h256,
      Nat.factorization_mul (mul_ne_zero hM0 h2430) hP0,
      Nat.factorization_mul hM0 h2430] at hEq
    simp only [Finsupp.add_apply] at hEq
    rw [Nat.factorization_prod_apply (fun _ _ => Nat.succ_ne_zero _),
        Nat.factorization_prod_apply (fun q hq => (hprime q hq).1.ne_zero)] at hEq
    have hM3 : M.factorization 3 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
    have hQ3 : (∑ q ∈ Q, q.factorization 3) = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      exact (hprime q hq).2.2
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hprime q hq).1).mp hd).symm
    have h243 : (243 : ℕ).factorization 3 = 5 := by
      rw [show (243 : ℕ) = 3^5 by decide, Nat.factorization_pow_self Nat.prime_three]
    rw [hQ3, hM3, h243] at hEq
    have hSum : (∑ q ∈ Q, (q+1).factorization 3) ≤ 5 := by
      have hLe : (∑ q ∈ Q, (q+1).factorization 3) ≤
          F.factorization 3 + (256 : ℕ).factorization 3 + ∑ q ∈ Q, (q+1).factorization 3 :=
        Nat.le_add_left _ _
      exact hLe.trans (by simpa only [zero_add, add_zero] using hEq.le)
    have hcost : 1 ≤ (r+1).factorization 3 := by
      apply Nat.pos_of_ne_zero
      intro h
      obtain h' | h' | h' := (Nat.factorization_eq_zero_iff (r+1) 3).mp h
      · exact h' Nat.prime_three
      · exact h' (by omega)
      · omega
    rw [← Finset.add_sum_erase Q (fun q => (q+1).factorization 3) hr] at hSum
    have hsub : (∑ q ∈ A, (q+1).factorization 3) ≤
        ∑ q ∈ Q.erase r, (q+1).factorization 3 :=
      Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    omega

end FermatAllocation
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

/-- Exclude bounded supports in the interval widened by the truncation error. -/
def H2 : Prop :=
  let mass := fun A : Finset ℕ => ∏ q ∈ A, (1+1/(q:ℚ))
  let admissible := fun A : Finset ℕ =>
    (∀ q ∈ A, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ A, p ∣ q+1 → p ∈ A) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ A, ∀ q' ∈ A,
      p ∣ q+1 → p ∣ q'+1 → q = q') ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ A, ¬p*p ∣ q+1) ∧
    (∑ q ∈ A, (q+1).factorization 3) ≤ 4
  ∀ P : Finset ℕ, admissible P → (∀ q ∈ P, q < 2^96) →
    ¬((243/128 : ℚ) - 1/2^79 ≤ mass P ∧ mass P < 243/128)

/-- The two bounded-support steps give the exclusion for arbitrary finite supports. -/
theorem excludes (h1 : H1) (h2 : H2) (A : Finset ℕ)
    (hA :
    (∀ q ∈ A, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ A, p ∣ q+1 → p ∈ A) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ A, ∀ q' ∈ A,
      p ∣ q+1 → p ∣ q'+1 → q = q') ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ A, ¬p*p ∣ q+1) ∧
    (∑ q ∈ A, (q+1).factorization 3) ≤ 4) :
    let mass := fun P : Finset ℕ => ∏ q ∈ P, (1+1/(q:ℚ))
    ((243/128 : ℚ) - 1/2^80 < mass A ∧ mass A < 243/128) → False := by
  intro mass hWin
  obtain ⟨P, _, hP, hBound, hLe, hGap⟩ := h1 A hA hWin.2
  change mass P ≤ mass A at hLe
  change mass A - mass P < 1/2^80 at hGap
  have hLow : (243/128 : ℚ) - 1/2^79 ≤ mass P := by
    have hLarge := hWin.1
    norm_num at hLarge hGap ⊢
    linarith
  exact h2 P hP hBound ⟨hLow, hLe.trans_lt hWin.2⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2
  refine ⟨511, ?_⟩
  intro t Q ht hprime _no23 _no137 _no547 F hbal hRoots
  obtain ⟨r, hr, s, hs, hrs, hrd, hsd, hrprog, hsprog, hr3⟩ := hRoots
  exact False.elim (by
    let A := (Q.erase r).erase s
    have haQ : A ⊆ Q := fun _ h => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)
    obtain ⟨cl, uniq, sq, cost⟩ :=
      FermatAllocation.erased_structure t Q ht hprime r s hr hs hrd hsd hr3 hbal
    exact excludes h1 h2 A ⟨fun q hq => hprime q (haQ hq), cl, uniq, sq, cost⟩
      (FermatAllocation.erased_window t Q ht (fun q hq => (hprime q hq).1)
        r s hr hs hrs hrprog hsprog hbal))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R3

example : _root_.OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R3.H1 → _root_.OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R3.H2 → _root_.OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := _root_.OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R3.main
#print axioms OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R3.main

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
theorem exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
def H2 : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, ∀ Q : Finset ℕ, 33≤t →
    (∀ p∈Q,p.Prime ∧ p≠2 ∧ p≠3) → 23∉Q → 137∉Q → 547∉Q →
    (2^(2^t)+1)*256*(∏ p∈Q,(p+1))=2^(2^t+1)*243*(∏ p∈Q,p) → t≤T

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1

open scoped BigOperators

namespace FermatAllocation

theorem single_erased_window (t : ℕ) (Q : Finset ℕ) (ht : 512 ≤ t)
    (hprime : ∀ q ∈ Q, q.Prime) (r : ℕ) (hr : r ∈ Q)
    (hdr : 2^(t+2) ∣ r-1)
    (hbal : (2^(2^t)+1)*256*(∏ q ∈ Q, (q+1)) =
      2^(2^t+1)*243*(∏ q ∈ Q, q)) :
    (243/128 : ℚ) - 1/2^80 < (∏ q ∈ Q.erase r, (1+1/(q:ℚ))) ∧
    (∏ q ∈ Q.erase r, (1+1/(q:ℚ))) < (243/128 : ℚ) := by
  classical
  let A := Q.erase r
  let f : ℕ → ℚ := fun q => 1+1/(q:ℚ)
  let W : ℚ := ∏ q ∈ A, f q
  let N : ℚ := 2^(2^t)
  have hN : 0 < N := by dsimp [N]; positivity
  have hr0 : 0 < (r : ℚ) := by exact_mod_cast (hprime r hr).pos
  have hprod : (∏ q ∈ Q, f q) = f r * W := by
    rw [← Finset.mul_prod_erase _ _ hr]
  have hQ0 : (∏ q ∈ Q, (q : ℚ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro q hq
    exact_mod_cast (hprime q hq).ne_zero
  have hQf : (∏ q ∈ Q, ((q:ℚ) + 1)) = (∏ q ∈ Q, (q : ℚ)) * (∏ q ∈ Q, f q) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro q hq
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (hprime q hq).ne_zero
    dsimp [f]
    field_simp
  have hbal' : (N+1)*256*(∏ q ∈ Q, ((q:ℚ)+1)) =
      (2*N)*243*(∏ q ∈ Q, (q:ℚ)) := by
    have H := congrArg (fun n : ℕ => (n : ℚ)) hbal
    push_cast at H
    simpa only [N, pow_succ' (2 : ℚ)] using H
  have heq : W * ((1+1/N)*f r) = (243/128 : ℚ) := by
    rw [hQf, hprod] at hbal'
    have H : (N+1)*256*(f r*W) = 2*N*243 := by
      apply mul_right_cancel₀ hQ0
      linear_combination hbal'
    have hcalc : (1 + 1/N) * N = N + 1 := by
      field_simp [ne_of_gt hN]
    apply mul_right_cancel₀ (ne_of_gt hN)
    calc
      W * ((1 + 1/N) * f r) * N = W * f r * ((1+1/N)*N) := by ring
      _ = (243/128 : ℚ) * N := by
        rw [hcalc]
        linear_combination H / 256
  have hW0 : 0 < W := by
    apply Finset.prod_pos
    intro q hq
    have hqa : q ∈ Q := Finset.mem_of_mem_erase hq
    have hq0 : 0 < (q : ℚ) := by exact_mod_cast (hprime q hqa).pos
    dsimp [f]
    positivity
  have afterRoot (a : ℕ) (ha : a.Prime) (hd : 2^(t+2) ∣ a-1) : 2^100 ≤ a := by
    have hp : 2^100 ≤ (2:ℕ)^(t+2) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hdiv := Nat.le_of_dvd (show 0 < a-1 by have := ha.two_le; omega) hd
    omega
  have hrL : (2:ℚ)^100 ≤ r := by exact_mod_cast afterRoot r (hprime r hr) hdr
  have hNL : (2:ℚ)^100 ≤ N := by
    have H : (100:ℕ) ≤ 2^t :=
      le_trans (by decide : 100 ≤ 2^10) (Nat.pow_le_pow_right (by decide) (by omega))
    exact pow_le_pow_right₀ (by norm_num) H
  have invBound (x : ℚ) (hx : (2:ℚ)^100 ≤ x) : 1+1/x ≤ 1+1/(2:ℚ)^100 := by
    gcongr
  have factorsLow (x : ℚ) (hx : 0 < x) : 1 < 1+1/x := by
    linarith [one_div_pos.mpr hx]
  have hfacLow : 1 < (1+1/N)*f r := by
    dsimp [f]
    exact one_lt_mul_of_le_of_lt (le_of_lt (factorsLow N hN)) (factorsLow r hr0)
  have hfacUp : (1+1/N)*f r ≤ (1+1/(2:ℚ)^100)^2 := by
    rw [pow_two]
    dsimp [f]
    gcongr
  change (243/128 : ℚ) - 1/2^80 < W ∧ W < _
  constructor
  · by_contra! H
    have hmul := mul_le_mul H hfacUp (le_of_lt hfacLow |>.trans' (by norm_num)) (by norm_num : (0:ℚ) ≤ 243/128 - 1/2^80)
    rw [heq] at hmul
    norm_num at hmul
  · calc
      W = W * 1 := (mul_one _).symm
      _ < W * ((1+1/N)*f r) := mul_lt_mul_of_pos_left hfacLow hW0
      _ = _ := heq

end FermatAllocation
namespace FermatAllocation

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow exists_prime_mod3)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R3 (H1 H2 excludes)

theorem exclude_balance (h1 : H1) (h2 : H2) (t : ℕ) (Q : Finset ℕ)
    (ht : 512 ≤ t) (hprime : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (hbal : (2^(2^t)+1)*256*(∏ q ∈ Q, (q+1)) =
      2^(2^t+1)*243*(∏ q ∈ Q, q)) : False := by
  let F : ℕ := 2^(2^t)+1
  have hf3 : F % 3 = 2 := by
    obtain ⟨k, hk⟩ := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega : t ≠ 0))
    dsimp [F]
    rw [hk, ← two_mul, pow_mul, Nat.add_mod, Nat.pow_mod]
    norm_num
  obtain ⟨r, hrp, hrd, hr3⟩ := exists_prime_mod3 F hf3
  have hr2 : r ≠ 2 := by
    rintro rfl
    have hbase : 2 ∣ 2^(2^t) := dvd_pow_self 2 (by positivity)
    dsimp [F] at hrd
    omega
  have hrthree : r ≠ 3 := by omega
  obtain ⟨_, seed, _, _, _, _, _, _⟩ :=
    facts (fun q hq => ⟨(hprime q hq).1, (hprime q hq).2.1⟩)
      (prime_dvd_prime_pow (e := 5) Nat.prime_three) hbal
  have hr : r ∈ Q := seed r hrp hr2 (by simpa using hrthree) hrd
  have hrprog : 2^(t+2) ∣ r-1 := by
    obtain ⟨k, hk⟩ := Nat.fermat_primeFactors_one_lt t r (by omega) hrp hrd
    exact ⟨k, by rw [hk, Nat.add_sub_cancel, Nat.mul_comm]⟩
  let A := Q.erase r
  have haQ : A ⊆ Q := Finset.erase_subset _ _
  obtain ⟨cl, uniq, sq, cost⟩ :=
    erased_structure t Q ht hprime r r hr hr hrd hrd hr3 hbal
  simp only [Finset.erase_idem] at cl uniq sq cost
  exact excludes h1 h2 A ⟨fun q hq => hprime q (haQ hq), cl, uniq, sq, cost⟩
    (single_erased_window t Q ht (fun q hq => (hprime q hq).1) r hr hrprog hbal)

end FermatAllocation

theorem bounded_fermat_from_checked_exclusion
    (h1 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R3.H1)
    (h2 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R3.H2) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
  refine ⟨511, ?_⟩
  intro t Q _h33 hprime _h23 _h137 _h547 hbal
  by_contra! ht
  exact FermatAllocation.exclude_balance h1 h2 t Q (by omega) hprime hbal

example : _root_.OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R3.H1 → _root_.OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R3.H2 → _root_.OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 :=
  _root_.bounded_fermat_from_checked_exclusion
#print axioms FermatAllocation.exclude_balance
#print axioms bounded_fermat_from_checked_exclusion
