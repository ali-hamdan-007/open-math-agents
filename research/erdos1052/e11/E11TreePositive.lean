import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3
import E11FiniteWeights

/-! The R3 tree bound with the positive-three leaves kept as a finite product. -/

namespace Erdos1052E11

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (master_gen B_anti one_add_le_B mersenne_bound two_pow_of_no_odd_prime
  two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3
open Erdos1052E11.FiniteWeights
open scoped BigOperators

set_option maxHeartbeats 1200000 in
open Classical in
theorem tree_positive_leaves {m : ℕ} {P F : Finset ℕ}
    (hm20 : 20 ≤ m) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hFP : F ⊆ P) (h3P : 3 ∉ P)
    (hFcl : ∀ q ∈ P \ F, ∀ c ∈ F, ¬ c ∣ q + 1)
    (h7F : 7 ∈ F)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hbase : (((1 + 3 ^ 11) * ∏ p ∈ F, (p + 1) : ℕ) : ℚ) /
      ((3 ^ 11 * ∏ p ∈ F, p : ℕ) : ℚ) ≤ (16384 / 10935) * (5 / 6)) :
    ∃ S : Finset ℕ, ∃ β : ℕ → ℚ,
      S ⊆ P \ F ∧
      (∀ q ∈ S, q.Prime ∧ 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1)) ∧
      (∀ q ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 3 ^ j) ∧
      (∀ q ∈ S, 3 ∣ q + 1) ∧
      (∀ q ∈ displayed, β q = weight q) ∧
      (2 : ℚ) ≤ coreAndMersenne * ∏ q ∈ S, β q := by
  classical
  have hFp : ∀ p ∈ F, p.Prime := fun p hp => (hP p (hFP hp)).1
  have hP' : ∀ p ∈ P \ F, p.Prime ∧ p ≠ 2 := fun p hp => hP p (Finset.mem_sdiff.mp hp).1
  have hE' := strip_subset3 hFP E
  have hK0 : 0 < 3 ^ 11 * ∏ p ∈ F, p :=
    Nat.mul_pos (by positivity) (Finset.prod_pos fun p hp => (hFp p hp).pos)
  let b73 : ℚ := (74 / 73) * (1460 / 1458)
  let b37 : ℚ := (38 / 37) * b73
  let b19 : ℚ := (20 / 19) * b37
  let b5 : ℚ := (6 / 5) * b19
  let b43 : ℚ := (44 / 43) * (258 / 256)
  let b11 : ℚ := (12 / 11) * b43
  let b67 : ℚ := (68 / 67) * (402 / 400)
  let b17 : ℚ := (18 / 17) * (102 / 100)
  let b137 : ℚ := (138 / 137) * (548 / 546)
  let b23 : ℚ := (24 / 23) * b137
  let b61 : ℚ := (62 / 61) * (488 / 486)
  let b31 : ℚ := (32 / 31) * b61
  let b281 : ℚ := (282 / 281) * (1124 / 1122)
  let b47 : ℚ := (48 / 47) * b281
  let b211 : ℚ := (212 / 211) * (422 / 420)
  let b53 : ℚ := (54 / 53) * b211
  let b71 : ℚ := (72 / 71) * (284 / 282)
  let b107 : ℚ := (108 / 107) * (642 / 640)
  let b127 : ℚ := (128 / 127) * (762 / 760)
  let b191 : ℚ := (192 / 191) * (4584 / 4582)
  let b383 : ℚ := (384 / 383) * (1532 / 1530)
  let b431 : ℚ := (432 / 431) * (1724 / 1722)
  let b647 : ℚ := (648 / 647) * (3882 / 3880)
  let β : ℕ → ℚ := fun x =>
    if x = 5 then b5 else if x = 19 then b19 else if x = 37 then b37 else if x = 73 then b73
    else if x = 11 then b11 else if x = 43 then b43 else if x = 17 then b17 else if x = 67 then b67
    else if x = 23 then b23 else if x = 137 then b137 else if x = 31 then b31 else if x = 61 then b61
    else if x = 47 then b47 else if x = 281 then b281 else if x = 53 then b53 else if x = 211 then b211
    else if x = 71 then b71 else if x = 107 then b107 else if x = 127 then b127 else if x = 191 then b191
    else if x = 383 then b383 else if x = 431 then b431 else if x = 647 then b647
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P \ F, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e1 : p = 5; · subst e1; simp only [β]; norm_num [b5, b19, b37, b73]
    by_cases e2 : p = 19; · subst e2; simp only [β]; norm_num [b19, b37, b73]
    by_cases e3 : p = 37; · subst e3; simp only [β]; norm_num [b37, b73]
    by_cases e4 : p = 73; · subst e4; simp only [β]; norm_num [b73]
    by_cases e5 : p = 11; · subst e5; simp only [β]; norm_num [b11, b43]
    by_cases e6 : p = 43; · subst e6; simp only [β]; norm_num [b43]
    by_cases e7 : p = 17; · subst e7; simp only [β]; norm_num [b17]
    by_cases e8 : p = 67; · subst e8; simp only [β]; norm_num [b67]
    by_cases e9 : p = 23; · subst e9; simp only [β]; norm_num [b23, b137]
    by_cases e10 : p = 137; · subst e10; simp only [β]; norm_num [b137]
    by_cases e11 : p = 31; · subst e11; simp only [β]; norm_num [b31, b61]
    by_cases e12 : p = 61; · subst e12; simp only [β]; norm_num [b61]
    by_cases e13 : p = 47; · subst e13; simp only [β]; norm_num [b47, b281]
    by_cases e14 : p = 281; · subst e14; simp only [β]; norm_num [b281]
    by_cases e15 : p = 53; · subst e15; simp only [β]; norm_num [b53, b211]
    by_cases e16 : p = 211; · subst e16; simp only [β]; norm_num [b211]
    by_cases e17 : p = 71; · subst e17; simp only [β]; norm_num [b71]
    by_cases e18 : p = 107; · subst e18; simp only [β]; norm_num [b107]
    by_cases e19 : p = 127; · subst e19; simp only [β]; norm_num [b127]
    by_cases e20 : p = 191; · subst e20; simp only [β]; norm_num [b191]
    by_cases e21 : p = 383; · subst e21; simp only [β]; norm_num [b383]
    by_cases e22 : p = 431; · subst e22; simp only [β]; norm_num [b431]
    by_cases e23 : p = 647; · subst e23; simp only [β]; norm_num [b647]
    simp only [β, if_neg e1, if_neg e2, if_neg e3, if_neg e4, if_neg e5, if_neg e6, if_neg e7,
      if_neg e8, if_neg e9, if_neg e10, if_neg e11, if_neg e12, if_neg e13, if_neg e14, if_neg e15,
      if_neg e16, if_neg e17, if_neg e18, if_neg e19, if_neg e20, if_neg e21, if_neg e22, if_neg e23]
    exact ⟨one_add_le_B (hP' p hp).1.two_le, le_refl _⟩
  have h4β : ∀ p ∈ P \ F, ∀ c ∈ P \ F, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ insert 3 F → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hmin hne
    have hpp := (hP' p hp).1; have hwp := (hBd p hp).2
    have hnodiv : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 3 → c' < c → ¬ c' ∣ p + 1 := by
      intro c' hc' h2' h3' hlt hcd
      by_cases hcf : c' ∈ F
      · exact hFcl p hp c' hcf hcd
      · have := hmin c' hc' h2' (by simp [h3', hcf]) hcd; omega
    have hcases : c = 5 ∨ c = 19 ∨ c = 37 ∨ c = 73 ∨ c = 11 ∨ c = 43 ∨ c = 17 ∨ c = 67 ∨
        c = 23 ∨ c = 137 ∨ c = 31 ∨ c = 61 ∨ c = 47 ∨ c = 281 ∨ c = 53 ∨ c = 211 ∨
        c = 71 ∨ c = 107 ∨ c = 127 ∨ c = 191 ∨ c = 383 ∨ c = 431 ∨ c = 647 := by
      by_contra hcon; push Not at hcon
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23⟩ := hcon
      exact hne (by simp only [β, if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_neg c6,
        if_neg c7, if_neg c8, if_neg c9, if_neg c10, if_neg c11, if_neg c12, if_neg c13, if_neg c14,
        if_neg c15, if_neg c16, if_neg c17, if_neg c18, if_neg c19, if_neg c20, if_neg c21, if_neg c22, if_neg c23])
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show β 5 = b5 by simp [β]]
      rcases nx5_z3 hpp hd with rfl | hfar
      · rw [show β 19 = b19 by simp [β]]; norm_num [b5, b19, b37, b73]
      · exact far_step (c := 5) (N := 29) (by norm_num) hfar hwp (by norm_num [b5, b19, b37, b73])
    · rw [show β 19 = b19 by simp [β]]
      rcases nx19_z3 hpp hd with rfl | hfar
      · rw [show β 37 = b37 by simp [β]]; norm_num [b19, b37, b73]
      · exact far_step (c := 19) (N := 113) (by norm_num) hfar hwp (by norm_num [b19, b37, b73])
    · rw [show β 37 = b37 by simp [β]]
      rcases nx37_z3 hpp hd with rfl | hfar
      · rw [show β 73 = b73 by simp [β]]; norm_num [b37, b73]
      · exact far_step (c := 37) (N := 443) (by norm_num) hfar hwp (by norm_num [b37, b73])
    · rw [show β 73 = b73 by simp [β]]
      exact far_step (c := 73) (N := 1459) (by norm_num)
        (nx73_z3 hpp hd (hnodiv 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num))) hwp (by norm_num [b73])
    · rw [show β 11 = b11 by simp [β]]
      rcases nx11_z3 hpp hd (hnodiv 5 Nat.prime_five (by norm_num) (by norm_num) (by norm_num)) with rfl | hfar
      · rw [show β 43 = b43 by simp [β]]; norm_num [b11, b43]
      · exact far_step (c := 11) (N := 131) (by norm_num) hfar hwp (by norm_num [b11, b43])
    · rw [show β 43 = b43 by simp [β]]
      exact far_step (c := 43) (N := 257) (by norm_num) (nx43_z3 hpp hd) hwp (by norm_num [b43])
    · rw [show β 17 = b17 by simp [β]]
      rcases nx17_z3 hpp hd with rfl | hfar
      · rw [show β 67 = b67 by simp [β]]; norm_num [b17, b67]
      · exact far_step (c := 17) (N := 101) (by norm_num) hfar hwp (by norm_num [b17])
    · rw [show β 67 = b67 by simp [β]]
      exact far_step (c := 67) (N := 401) (by norm_num) (nx67_z3 hpp hd) hwp (by norm_num [b67])
    · rw [show β 23 = b23 by simp [β]]
      rcases nx23_z3 hpp hd (hnodiv 5 Nat.prime_five (by norm_num) (by norm_num) (by norm_num)) with rfl | hfar
      · rw [show β 137 = b137 by simp [β]]; norm_num [b23, b137]
      · exact far_step (c := 23) (N := 367) (by norm_num) hfar hwp (by norm_num [b23, b137])
    · rw [show β 137 = b137 by simp [β]]
      exact far_step (c := 137) (N := 547) (by norm_num) (nx137_z3 hpp hd) hwp (by norm_num [b137])
    · rw [show β 31 = b31 by simp [β]]
      rcases nx31_z3 hpp hd (hnodiv 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) with rfl | hfar
      · rw [show β 61 = b61 by simp [β]]; norm_num [b31, b61]
      · exact far_step (c := 31) (N := 557) (by norm_num) hfar hwp (by norm_num [b31, b61])
    · rw [show β 61 = b61 by simp [β]]
      exact far_step (c := 61) (N := 487) (by norm_num) (nx61_z3 hpp hd) hwp (by norm_num [b61])
    · rw [show β 47 = b47 by simp [β]]
      rcases nx47_z3 hpp hd with rfl | hfar
      · rw [show β 281 = b281 by simp [β]]; norm_num [b47, b281]
      · exact far_step (c := 47) (N := 563) (by norm_num) hfar hwp (by norm_num [b47, b281])
    · rw [show β 281 = b281 by simp [β]]
      exact far_step (c := 281) (N := 1123) (by norm_num) (nx281_z3 hpp hd) hwp (by norm_num [b281])
    · rw [show β 53 = b53 by simp [β]]
      rcases nx53_z3 hpp hd with rfl | hfar
      · rw [show β 211 = b211 by simp [β]]; norm_num [b53, b211]
      · exact far_step (c := 53) (N := 317) (by norm_num) hfar hwp (by norm_num [b53, b211])
    · rw [show β 211 = b211 by simp [β]]
      exact far_step (c := 211) (N := 421) (by norm_num) (nx211_z3 hpp hd) hwp (by norm_num [b211])
    · rw [show β 71 = b71 by simp [β]]
      exact far_step (c := 71) (N := 283) (by norm_num) (nx71_z3 hpp hd) hwp (by norm_num [b71])
    · rw [show β 107 = b107 by simp [β]]
      exact far_step (c := 107) (N := 641) (by norm_num) (nx107_z3 hpp hd) hwp (by norm_num [b107])
    · rw [show β 127 = b127 by simp [β]]
      exact far_step (c := 127) (N := 761) (by norm_num) (nx127_z3 hpp hd) hwp (by norm_num [b127])
    · rw [show β 191 = b191 by simp [β]]
      exact far_step (c := 191) (N := 4583) (by norm_num)
        (nx191_z3 hpp hd (hnodiv 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num))) hwp (by norm_num [b191])
    · rw [show β 383 = b383 by simp [β]]
      exact far_step (c := 383) (N := 1531) (by norm_num) (nx383_z3 hpp hd) hwp (by norm_num [b383])
    · rw [show β 431 = b431 by simp [β]]
      exact far_step (c := 431) (N := 1723) (by norm_num) (nx431_z3 hpp hd) hwp (by norm_num [b431])
    · rw [show β 647 = b647 by simp [β]]
      exact far_step (c := 647) (N := 3881) (by norm_num) (nx647_z3 hpp hd) hwp (by norm_num [b647])
  obtain ⟨L, hLP', hLleaf, hmain⟩ := master_gen hP' (hK_strip3 hFp) hK0 hE' β hBd h4β
  have hleaf3 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3 := by
    intro q hq c hc h2 hd
    rcases Finset.mem_insert.mp (hLleaf q hq c hc h2 hd) with rfl | hcf
    · rfl
    · exact absurd hd (hFcl q (hLP' hq) c hcf)
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx => lt_of_lt_of_le (by positivity) (hBd x (hLP' hx)).1
  let w31 := b31
  let ex31 : Prop := False
  have h31 : ex31 → 31 ∉ P \ F := fun h => h.elim
  have hw31 : w31 = if ex31 then 1 else (32 / 31) * ((62 / 61) * (488 / 486)) := by
    simp [w31, ex31, b31, b61]
  have hw31_bd : 1 ≤ w31 ∧ w31 ≤ 32 / 30 := by norm_num [w31, b31, b61]
  let β' : ℕ → ℚ := fun x => if x = 3 ∨ x = 7 then 1 else if x = 31 then w31 else β x
  have hM : ∏ x ∈ L.filter (fun x => ¬ 3 ∣ x + 1), β x ≤ (w31 * b127) * (2048 / 2047) := by
    have hEq : ∏ x ∈ L.filter (fun x => ¬ 3 ∣ x + 1), β x =
        ∏ x ∈ L.filter (fun x => ¬ 3 ∣ x + 1), β' x := by
      refine Finset.prod_congr rfl fun x hx => ?_
      have hxPF := hLP' (Finset.mem_filter.mp hx).1
      have hne37 : ¬ (x = 3 ∨ x = 7) := by
        rintro (rfl | rfl)
        · exact h3P (Finset.mem_sdiff.mp hxPF).1
        · exact (Finset.mem_sdiff.mp hxPF).2 h7F
      by_cases hx31 : x = 31
      · subst hx31; have hn31 : ¬ ex31 := fun h => h31 h hxPF
        simp [β', β, hw31, hn31, b31, b61]
      · simp [β', hne37, hx31]
    rw [hEq]
    have h := mersenne_bound β' (L.filter (fun x => ¬ 3 ∣ x + 1))
      (fun x hx => (hP' x (hLP' (Finset.mem_filter.mp hx).1)).1)
      (fun x hx => by
        obtain ⟨hxL, hn3⟩ := Finset.mem_filter.mp hx
        exact two_pow_of_no_odd_prime (fun c hc h2 hd => hn3 (hleaf3 x hxL c hc h2 hd ▸ hd)))
      (fun x hx => by
        have hxL := (Finset.mem_filter.mp hx).1; have hxPF := hLP' hxL
        have hne37 : ¬ (x = 3 ∨ x = 7) := by
          rintro (rfl | rfl)
          · exact h3P (Finset.mem_sdiff.mp hxPF).1
          · exact (Finset.mem_sdiff.mp hxPF).2 h7F
        by_cases hx31 : x = 31
        · subst hx31; rw [show β' 31 = w31 by simp [β']]; exact ⟨by linarith, by linarith⟩
        · simp only [β', if_neg hne37, if_neg hx31]; exact ⟨hpos x hxL, (hBd x hxPF).2⟩)
      (by rw [show β' 3 = 1 by simp [β'], show β' 7 = 1 by simp [β'],
            show β' 31 = w31 by simp [β'], show β' 127 = b127 by simp [β', β]]
          exact ⟨le_refl _, le_refl _, hw31_bd.1, by norm_num [b127]⟩)
    rw [show β' 3 = 1 by simp [β'], show β' 7 = 1 by simp [β'],
      show β' 31 = w31 by simp [β'], show β' 127 = b127 by simp [β', β]] at h
    linarith
  set S := L.filter (fun x => 3 ∣ x + 1)
  have hSform : ∀ q ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 3 ^ j := by
    intro q hq; obtain ⟨hqL, hq3⟩ := Finset.mem_filter.mp hq
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := q + 1) (z := 3) (by omega)
      (hleaf3 q hqL)
    have hk1 : 1 ≤ k := by
      by_contra h0; have hk0 : k = 0 := by omega
      have hodd : Odd q := (hP' q (hLP' hqL)).1.odd_of_ne_two (hP' q (hLP' hqL)).2
      have h3o : Odd (3 ^ j) := Odd.pow (by decide)
      rw [hk0, pow_zero, one_mul] at hkj; rw [← hkj] at h3o
      rcases hodd with ⟨u, hu⟩; rcases h3o with ⟨v, hv⟩; omega
    have hj1 : 1 ≤ j := by
      by_contra h0; have hj0 : j = 0 := by omega
      rw [hj0, pow_zero, mul_one] at hkj
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
        (Nat.prime_three.dvd_of_dvd_pow (hkj ▸ hq3)); omega
    exact ⟨k, j, hk1, hj1, hkj⟩
  have hSL : S ⊆ L := Finset.filter_subset _ _
  have hS0 : 0 ≤ ∏ q ∈ S, β q := Finset.prod_nonneg fun q hq => (hpos q (hSL hq)).le
  have hsum :
      (∏ q ∈ S, β q) * (∏ q ∈ L.filter (fun x => ¬ 3 ∣ x + 1), β q) =
        ∏ q ∈ L, β q := Finset.prod_filter_mul_prod_filter_not L (fun x => 3 ∣ x + 1) β
  have hleafWeight :
      ∏ q ∈ L, β q ≤ ((w31 * b127) * (2048 / 2047)) * (∏ q ∈ S, β q) := by
    rw [← hsum]
    exact (mul_le_mul_of_nonneg_left hM hS0).trans_eq (mul_comm _ _)
  have h20 : (1 : ℚ) + 1 / (2 : ℚ) ^ m ≤ 1 + 1 / (2 : ℚ) ^ 20 := by
    have hp : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm20
    have hd := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < 2 ^ 20) hp
    linarith
  have hK : 0 ≤ (16384 / 10935 : ℚ) * (5 / 6) := by norm_num
  have hM0 : 0 ≤ (w31 * b127) * (2048 / 2047) := by positivity
  have hprod0 : 0 ≤ ∏ q ∈ L, β q := Finset.prod_nonneg fun q hq => (hpos q hq).le
  have hb := hmain.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hbase (by positivity)) hprod0)
  have hW := (hb.trans (mul_le_mul_of_nonneg_left hleafWeight (by positivity))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h20 hK) (mul_nonneg hM0 hS0))
  refine ⟨S, β, fun q hq => hLP' (hSL hq), ?_, hSform, ?_, ?_, ?_⟩
  · intro q hq
    have hqL := hSL hq
    exact ⟨(hP' q (hLP' hqL)).1, (hpos q hqL).le, (hBd q (hLP' hqL)).2⟩
  · exact fun q hq => (Finset.mem_filter.mp hq).2
  · intro q hq
    simp only [displayed, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [β, weight, b5, b19, b37, b73, b23, b137, b47, b281, b191,
        b383, b71, b53, b211, b107, b431, b647]
  · refine hW.trans_eq ?_
    unfold coreAndMersenne w31 b31 b61 b127
    ring

end Erdos1052E11

#print axioms Erdos1052E11.tree_positive_leaves
