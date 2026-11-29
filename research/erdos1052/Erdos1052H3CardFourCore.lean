import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Choose

/-!
The natural unitary product identity and its rational weight identity exclude
at most three repeated odd prime factors under the Erdős 1052 H3 hypotheses.
-/

namespace Erdos1052H3CardFour

open scoped BigOperators

private theorem geometric_sum_le (r : ℚ) (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ i ∈ Finset.range m, r ^ i ≤ (1 - r)⁻¹ := by
  rw [inv_eq_one_div]
  apply (le_div_iff₀ (sub_pos.mpr hr1)).mpr
  rw [geom_sum_mul_neg]
  have := pow_nonneg hr0 m
  linarith

private theorem sum_geometric4 {P : Finset ℕ} {b c d e : ℕ → ℕ}
    (hinj : Set.InjOn (fun p => (b p, c p, d p, e p)) (↑P : Set ℕ))
    {a f g j C : ℚ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hf0 : 0 ≤ f) (hf1 : f < 1)
    (hg0 : 0 ≤ g) (hg1 : g < 1) (hj0 : 0 ≤ j) (hj1 : j < 1) (hC : 0 ≤ C)
    (hterm : ∀ p ∈ P, (1 : ℚ) / ((p : ℚ) + 1) ≤ C * (a ^ b p * (f ^ c p * (g ^ d p * j ^ e p)))) :
    (∑ p ∈ P, (1 : ℚ) / ((p : ℚ) + 1)) ≤
      C * ((1 - a)⁻¹ * ((1 - f)⁻¹ * ((1 - g)⁻¹ * (1 - j)⁻¹))) := by
  classical
  let M := P.sup (fun p => b p + c p + d p + e p) + 1
  let R := Finset.range M
  let B := R ×ˢ (R ×ˢ (R ×ˢ R))
  let F := fun t : ℕ × ℕ × ℕ × ℕ => a ^ t.1 * (f ^ t.2.1 * (g ^ t.2.2.1 * j ^ t.2.2.2))
  have hmaps : P.image (fun p => (b p, c p, d p, e p)) ⊆ B := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    have hv := Finset.le_sup (f := fun p => b p + c p + d p + e p) hp
    simp only [B, R, M, Finset.mem_product, Finset.mem_range]
    omega
  calc
    _ ≤ ∑ p ∈ P, C * F (b p, c p, d p, e p) := Finset.sum_le_sum hterm
    _ = C * ∑ t ∈ P.image (fun p => (b p, c p, d p, e p)), F t := by
      rw [Finset.sum_image hinj, Finset.mul_sum]
    _ ≤ C * ∑ t ∈ B, F t := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hmaps
        (fun t _ _ => by dsimp [F]; positivity)) hC
    _ = C * ((∑ i ∈ R, a ^ i) * ((∑ i ∈ R, f ^ i) * ((∑ i ∈ R, g ^ i) * ∑ i ∈ R, j ^ i))) := by
      simp only [B, F, Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ _ := by
      have h1 := geometric_sum_le a ha0 ha1 M
      have h2 := geometric_sum_le f hf0 hf1 M
      have h3 := geometric_sum_le g hg0 hg1 M
      have h4 := geometric_sum_le j hj0 hj1 M
      dsimp [R]
      gcongr

private def ratio (q k : ℕ) : ℚ := if k = 0 then 0 else (1 / (q : ℚ)) ^ k

private theorem ratio_nonneg (q k : ℕ) : 0 ≤ ratio q k := by
  unfold ratio
  split <;> positivity

private theorem ratio_lt_one {q : ℕ} (hq : 2 ≤ q) (k : ℕ) : ratio q k < 1 := by
  unfold ratio
  split
  · norm_num
  · have hq' : (1 : ℚ) < q := by exact_mod_cast (show 1 < q by omega)
    exact pow_lt_one₀ (by positivity) ((div_lt_iff₀ (by positivity)).mpr (by simpa using hq')) (by omega)

private theorem inv_pow_coordinate (q lo step x : ℕ) (hx : ∃ i : ℕ, x = lo + step * i) :
    (1 / (q : ℚ)) ^ x = (1 / (q : ℚ)) ^ lo * ratio q step ^ ((x - lo) / step) := by
  obtain ⟨i, rfl⟩ := hx
  by_cases hstep : step = 0
  · simp [hstep]
  · rw [pow_add, pow_mul, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hstep)]
    simp [ratio, hstep]

private theorem coordinate_recovers (lo step x : ℕ) (hx : ∃ i : ℕ, x = lo + step * i) :
    x = lo + step * ((x - lo) / step) := by
  obtain ⟨i, rfl⟩ := hx
  by_cases hstep : step = 0
  · simp [hstep]
  · rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hstep)]

/-- A product of four geometric sums bounds the reciprocal mass in a prescribed exponent box. -/
private theorem reciprocal_box {P : Finset ℕ} {z w Z W : ℕ} {b c d e : ℕ → ℕ}
    (hz : Z ≤ z) (hZ : 2 ≤ Z) (hw : W ≤ w) (hW : 2 ≤ W)
    (hprod : ∀ p ∈ P, p + 1 = 2 ^ b p * 5 ^ c p * z ^ d p * w ^ e p)
    (b₀ c₀ d₀ e₀ bs cs ds es : ℕ)
    (hbox : ∀ p ∈ P, (∃ i : ℕ, b p = b₀ + bs * i) ∧ (∃ i : ℕ, c p = c₀ + cs * i) ∧
      (∃ i : ℕ, d p = d₀ + ds * i) ∧ (∃ i : ℕ, e p = e₀ + es * i)) :
    (∑ p ∈ P, (1 : ℚ) / ((p : ℚ) + 1)) ≤
      ((1 / (2 : ℚ)) ^ b₀ * (1 / (5 : ℚ)) ^ c₀ * (1 / (Z : ℚ)) ^ d₀ * (1 / (W : ℚ)) ^ e₀) *
      ((1 - ratio 2 bs)⁻¹ * ((1 - ratio 5 cs)⁻¹ * ((1 - ratio Z ds)⁻¹ * (1 - ratio W es)⁻¹))) := by
  let B := fun p => (b p - b₀) / bs
  let C := fun p => (c p - c₀) / cs
  let D := fun p => (d p - d₀) / ds
  let E := fun p => (e p - e₀) / es
  have hinj : Set.InjOn (fun p => (B p, C p, D p, E p)) (↑P : Set ℕ) := by
    intro p hp q hq heq
    change p ∈ P at hp
    change q ∈ P at hq
    obtain ⟨hbp, hcp, hdp, hep⟩ := hbox p hp
    obtain ⟨hbq, hcq, hdq, heq'⟩ := hbox q hq
    simp only [Prod.mk.injEq] at heq
    have hb : b p = b q := by
      rw [coordinate_recovers _ _ _ hbp, coordinate_recovers _ _ _ hbq]
      rw [show (b p - b₀) / bs = (b q - b₀) / bs from heq.1]
    have hc : c p = c q := by
      rw [coordinate_recovers _ _ _ hcp, coordinate_recovers _ _ _ hcq]
      rw [show (c p - c₀) / cs = (c q - c₀) / cs from heq.2.1]
    have hd : d p = d q := by
      rw [coordinate_recovers _ _ _ hdp, coordinate_recovers _ _ _ hdq]
      rw [show (d p - d₀) / ds = (d q - d₀) / ds from heq.2.2.1]
    have he : e p = e q := by
      rw [coordinate_recovers _ _ _ hep, coordinate_recovers _ _ _ heq']
      rw [show (e p - e₀) / es = (e q - e₀) / es from heq.2.2.2]
    have hpq := (hprod p hp).trans (by rw [hb, hc, hd, he, ← hprod q hq])
    omega
  refine sum_geometric4 hinj (ratio_nonneg _ _) (ratio_lt_one (by decide) _)
    (ratio_nonneg _ _) (ratio_lt_one (by decide) _)
    (ratio_nonneg _ _) (ratio_lt_one hZ _)
    (ratio_nonneg _ _) (ratio_lt_one hW _) (by positivity) ?_
  intro p hp
  obtain ⟨hbp, hcp, hdp, hep⟩ := hbox p hp
  have hle : 2 ^ b p * 5 ^ c p * Z ^ d p * W ^ e p ≤ p + 1 := by
    rw [hprod p hp]
    gcongr
  have hle' : (2 : ℚ) ^ b p * (5 : ℚ) ^ c p * (Z : ℚ) ^ d p * (W : ℚ) ^ e p ≤
      (p : ℚ) + 1 := by exact_mod_cast hle
  have hZpos : (0 : ℚ) < Z := by exact_mod_cast (show 0 < Z by omega)
  have hWpos : (0 : ℚ) < W := by exact_mod_cast (show 0 < W by omega)
  calc
    _ ≤ 1 / ((2 : ℚ) ^ b p * (5 : ℚ) ^ c p * (Z : ℚ) ^ d p * (W : ℚ) ^ e p) :=
      one_div_le_one_div_of_le (by positivity) hle'
    _ = (1 / (2 : ℚ)) ^ b p * (1 / (5 : ℚ)) ^ c p * (1 / (Z : ℚ)) ^ d p *
        (1 / (W : ℚ)) ^ e p := by
      simp [one_div, mul_comm, mul_left_comm]
    _ = _ := by
      dsimp [B, C, D, E]
      have hB := inv_pow_coordinate 2 _ _ _ hbp
      have hC := inv_pow_coordinate 5 _ _ _ hcp
      push_cast at hB hC
      rw [hB, hC, inv_pow_coordinate Z _ _ _ hdp, inv_pow_coordinate W _ _ _ hep]
      ring

private theorem add_filter_bounds {P : Finset ℕ} (pred : ℕ → Prop) [DecidablePred pred]
    {A B : ℚ}
    (hA : ∑ p ∈ P.filter pred, (1 : ℚ) / ((p : ℚ) + 1) ≤ A)
    (hB : ∑ p ∈ P.filter (fun p => ¬ pred p), (1 : ℚ) / ((p : ℚ) + 1) ≤ B) :
    ∑ p ∈ P, (1 : ℚ) / ((p : ℚ) + 1) ≤ A + B := by
  rw [← Finset.sum_filter_add_sum_filter_not P pred]
  exact add_le_add hA hB

private theorem leaf_base_bound {P : Finset ℕ} {z w : ℕ} {b c d e : ℕ → ℕ}
    (hz : 257 ≤ z) (hw : 7 ≤ w)
    (hprod : ∀ p ∈ P, p + 1 = 2 ^ b p * 5 ^ c p * z ^ d p * w ^ e p)
    (hb : ∀ p ∈ P, 1 ≤ b p) (hp13 : ∀ p ∈ P, 13 ≤ p)
    (hd : ∀ p ∈ P, d p = 0) (he : ∀ p ∈ P, e p = 0)
    (hodd : ∀ p ∈ P, (b p + c p) % 2 = 1) :
    ∑ p ∈ P, (1 : ℚ) / ((p : ℚ) + 1) ≤ 5 / 36 := by
  have hnone : ∑ p ∈ P.filter (fun p => c p = 0), (1 : ℚ) / ((p : ℚ) + 1) ≤ 1 / 24 := by
    refine (reciprocal_box hz (by decide) hw (by decide)
      (fun p hp => hprod p (Finset.mem_filter.mp hp).1) 5 0 0 0 2 0 0 0 ?_).trans (by norm_num [ratio])
    intro p hp
    obtain ⟨hp, hc⟩ := Finset.mem_filter.mp hp
    have h := hodd p hp
    have h2 := hb p hp
    have h3 := hp13 p hp
    have hbp : 5 ≤ b p := by
      by_contra ht
      have hb13 : b p = 1 ∨ b p = 3 := by omega
      have hk := hprod p hp
      rcases hb13 with hb13 | hb13 <;> norm_num [hb13, hc, hd p hp, he p hp] at hk <;> omega
    exact ⟨⟨(b p - 5) / 2, by omega⟩, ⟨0, by simpa⟩, ⟨0, by simpa using hd p hp⟩, ⟨0, by simpa using he p hp⟩⟩
  have hpos : ∑ p ∈ P.filter (fun p => ¬ c p = 0), (1 : ℚ) / ((p : ℚ) + 1) ≤ 5 / 72 + 1 / 36 := by
    let P' := P.filter (fun p => ¬ c p = 0)
    change ∑ p ∈ P', (1 : ℚ) / ((p : ℚ) + 1) ≤ _
    have hmem : ∀ p ∈ P', p ∈ P ∧ c p ≠ 0 := fun p hp => Finset.mem_filter.mp hp
    apply add_filter_bounds (fun p => c p % 2 = 1)
    · refine (reciprocal_box hz (by decide) hw (by decide)
        (fun p hp => hprod p (hmem p (Finset.mem_filter.mp hp).1).1)
        2 1 0 0 2 2 0 0 ?_).trans (by norm_num [ratio])
      intro p hp
      obtain ⟨hp, hc⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp, _⟩ := hmem p hp
      have h := hodd p hp
      have hb' := hb p hp
      exact ⟨⟨(b p - 2) / 2, by omega⟩, ⟨(c p - 1) / 2, by omega⟩,
        ⟨0, by simpa using hd p hp⟩, ⟨0, by simpa using he p hp⟩⟩
    · refine (reciprocal_box hz (by decide) hw (by decide)
        (fun p hp => hprod p (hmem p (Finset.mem_filter.mp hp).1).1)
        1 2 0 0 2 2 0 0 ?_).trans (by norm_num [ratio])
      intro p hp
      obtain ⟨hp, hc⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp, hc'⟩ := hmem p hp
      have h := hodd p hp
      exact ⟨⟨(b p - 1) / 2, by omega⟩, ⟨(c p - 2) / 2, by omega⟩,
        ⟨0, by simpa using hd p hp⟩, ⟨0, by simpa using he p hp⟩⟩
  exact (add_filter_bounds (fun p => c p = 0) hnone hpos).trans (by norm_num)

private theorem leaf_last_bound {P : Finset ℕ} {z w : ℕ} {b c d e : ℕ → ℕ}
    (hz : 257 ≤ z) (hw : w = 7 ∨ 11 ≤ w)
    (hprod : ∀ p ∈ P, p + 1 = 2 ^ b p * 5 ^ c p * z ^ d p * w ^ e p)
    (hb : ∀ p ∈ P, 1 ≤ b p) (he : ∀ p ∈ P, 1 ≤ e p)
    (hodd : w = 7 → ∀ p ∈ P, d p = 0 → (b p + c p) % 2 = 1) :
    ∑ p ∈ P, (1 : ℚ) / ((p : ℚ) + 1) ≤ 31 / 240 := by
  rcases hw with hw | hw
  · have hw7 : 7 ≤ w := by omega
    have hzero : ∑ p ∈ P.filter (fun p => d p = 0), (1 : ℚ) / ((p : ℚ) + 1) ≤
        5 / 432 + 25 / 216 := by
      let P' := P.filter (fun p => d p = 0)
      change ∑ p ∈ P', (1 : ℚ) / ((p : ℚ) + 1) ≤ _
      have hmem : ∀ p ∈ P', p ∈ P ∧ d p = 0 := fun p hp => Finset.mem_filter.mp hp
      apply add_filter_bounds (fun p => c p % 2 = 1)
      · refine (reciprocal_box hz (by decide) hw7 (by decide)
          (fun p hp => hprod p (hmem p (Finset.mem_filter.mp hp).1).1)
          2 1 0 1 2 2 0 1 ?_).trans (by norm_num [ratio])
        intro p hp
        obtain ⟨hp, hc⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp, hd⟩ := hmem p hp
        have h := hodd hw p hp hd
        have hb' := hb p hp
        have he' := he p hp
        exact ⟨⟨(b p - 2) / 2, by omega⟩, ⟨(c p - 1) / 2, by omega⟩, ⟨0, by simpa⟩,
          ⟨e p - 1, by omega⟩⟩
      · refine (reciprocal_box hz (by decide) hw7 (by decide)
          (fun p hp => hprod p (hmem p (Finset.mem_filter.mp hp).1).1)
          1 0 0 1 2 2 0 1 ?_).trans (by norm_num [ratio])
        intro p hp
        obtain ⟨hp, hc⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp, hd⟩ := hmem p hp
        have h := hodd hw p hp hd
        have he' := he p hp
        exact ⟨⟨(b p - 1) / 2, by omega⟩, ⟨c p / 2, by omega⟩, ⟨0, by simpa⟩,
          ⟨e p - 1, by omega⟩⟩
    have hpos : ∑ p ∈ P.filter (fun p => ¬ d p = 0), (1 : ℚ) / ((p : ℚ) + 1) ≤ 5 / 6144 := by
      refine (reciprocal_box hz (by decide) hw7 (by decide)
        (fun p hp => hprod p (Finset.mem_filter.mp hp).1) 1 0 1 1 1 1 1 1 ?_).trans (by norm_num [ratio])
      intro p hp
      obtain ⟨hp, hd⟩ := Finset.mem_filter.mp hp
      have hb' := hb p hp
      have he' := he p hp
      exact ⟨⟨b p - 1, by omega⟩, ⟨c p, by simp⟩, ⟨d p - 1, by omega⟩, ⟨e p - 1, by omega⟩⟩
    exact (add_filter_bounds (fun p => d p = 0) hzero hpos).trans (by norm_num)
  · refine (reciprocal_box hz (by decide) hw (by decide) hprod
      1 0 0 1 1 1 1 1 ?_).trans (by norm_num [ratio])
    intro p hp
    have hb' := hb p hp
    have he' := he p hp
    exact ⟨⟨b p - 1, by omega⟩, ⟨c p, by simp⟩, ⟨d p, by simp⟩, ⟨e p - 1, by omega⟩⟩

/-- Bound the shifted reciprocal sum for leaves supported on the three repeated primes. -/
theorem leaf_sum_bound {P : Finset ℕ} {z w : ℕ} {b c d e : ℕ → ℕ}
    (hz : 257 ≤ z) (hw : w = 7 ∨ 11 ≤ w)
    (hprod : ∀ p ∈ P, p + 1 = 2 ^ b p * 5 ^ c p * z ^ d p * w ^ e p)
    (hb : ∀ p ∈ P, 1 ≤ b p) (hp13 : ∀ p ∈ P, 13 ≤ p)
    (hodd : ∀ p ∈ P, d p = 0 → (e p = 0 ∨ w = 7) → (b p + c p) % 2 = 1) :
    ∑ p ∈ P, (1 : ℚ) / ((p : ℚ) + 1) ≤ 5 / 36 + 5 / 1024 + 31 / 240 := by
  have hw7 : 7 ≤ w := by omega
  apply add_filter_bounds (fun p => e p = 0)
  · let P' := P.filter (fun p => e p = 0)
    change ∑ p ∈ P', (1 : ℚ) / ((p : ℚ) + 1) ≤ _
    have hmem : ∀ p ∈ P', p ∈ P ∧ e p = 0 := fun p hp => Finset.mem_filter.mp hp
    apply add_filter_bounds (fun p => d p = 0)
    · apply leaf_base_bound hz hw7
      · exact fun p hp => hprod p (hmem p (Finset.mem_filter.mp hp).1).1
      · exact fun p hp => hb p (hmem p (Finset.mem_filter.mp hp).1).1
      · exact fun p hp => hp13 p (hmem p (Finset.mem_filter.mp hp).1).1
      · exact fun p hp => (Finset.mem_filter.mp hp).2
      · exact fun p hp => (hmem p (Finset.mem_filter.mp hp).1).2
      · intro p hp
        obtain ⟨hp, hd⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp, he⟩ := hmem p hp
        exact hodd p hp hd (Or.inl he)
    · refine (reciprocal_box hz (by decide) hw7 (by decide)
        (fun p hp => hprod p (hmem p (Finset.mem_filter.mp hp).1).1)
        1 0 1 0 1 1 1 0 ?_).trans (by norm_num [ratio])
      intro p hp
      obtain ⟨hp, hd⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp, he⟩ := hmem p hp
      have hb' := hb p hp
      exact ⟨⟨b p - 1, by omega⟩, ⟨c p, by simp⟩, ⟨d p - 1, by omega⟩, ⟨0, by simpa⟩⟩
  · apply leaf_last_bound hz hw
    · exact fun p hp => hprod p (Finset.mem_filter.mp hp).1
    · exact fun p hp => hb p (Finset.mem_filter.mp hp).1
    · intro p hp
      have := (Finset.mem_filter.mp hp).2
      omega
    · exact fun hw p hp hd => hodd p (Finset.mem_filter.mp hp).1 hd (Or.inr hw)

end Erdos1052H3CardFour

namespace Erdos1052H3CardFour

open scoped BigOperators
private theorem fact_pos {n p : ℕ} (hp : p ∈ n.primeFactors) : 1 ≤ n.factorization p := by
  have h : p ∈ n.factorization.support := by rwa [Nat.support_factorization]
  have := Finsupp.mem_support_iff.mp h
  omega

private theorem factor_le_two {q e : ℕ} (hq : 1 ≤ q) (he : 2 ≤ e) :
    1 + 1 / (q : ℚ) ^ e ≤ 1 + 1 / (q : ℚ) ^ 2 := by
  have h1 : (q : ℚ) ^ 2 ≤ (q : ℚ) ^ e := by
    have : q ^ 2 ≤ q ^ e := Nat.pow_le_pow_right (by omega) he
    exact_mod_cast this
  have h0 : (0 : ℚ) < (q : ℚ) ^ 2 := pow_pos (by exact_mod_cast hq) 2
  have := one_div_le_one_div_of_le h0 h1
  linarith

private theorem one_le_prod_rat (s : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem prod_le_of_subset_rat {s t : Finset ℕ} (f : ℕ → ℚ) (hst : s ⊆ t) (hf : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hst]
  have h0 : 0 ≤ ∏ i ∈ s, f i :=
    le_trans zero_le_one (one_le_prod_rat s f fun i hi => hf i (hst hi))
  have h1 := one_le_prod_rat (t \ s) f fun i hi => hf i (Finset.mem_sdiff.mp hi).1
  nlinarith

private theorem dvd_n_of_dvd_component {n p q : ℕ} (hbalance : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 1 + p ^ n.factorization p) : q ∣ n := by
  have E := hbalance
  rw [← Finset.mul_prod_erase _ _ hp] at E
  have hd2n : q ∣ 2 * n := E ▸ hd.mul_right _
  rcases hq.dvd_mul.mp hd2n with hq_2 | hqn
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq_2) hq2
  · exact hqn

theorem simple_source_unique {n p r q : ℕ} (hn : n ≠ 0) (hbalance : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n)
    (hp : p ∈ n.primeFactors) (hr : r ∈ n.primeFactors)
    (hp1 : n.factorization p = 1) (hr1 : n.factorization r = 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq1 : n.factorization q = 1)
    (hqp : q ∣ p + 1) (hqr : q ∣ r + 1) : p = r := by
  by_contra hne
  let f := fun x : ℕ => 1 + x ^ n.factorization x
  have hsub : ({p, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hp
    · exact hr
  have hprod := Finset.prod_dvd_prod_of_subset {p, r} n.primeFactors f hsub
  rw [Finset.prod_insert (by simpa using hne), Finset.prod_singleton] at hprod
  change f p * f r ∣ ∏ x ∈ n.primeFactors, f x at hprod
  have hqpr : q ^ 2 ∣ f p * f r := by
    simpa [f, hp1, hr1, pow_two, add_comm] using (Nat.mul_dvd_mul hqp hqr)
  have ht := hqpr.trans hprod
  change q ^ 2 ∣ ∏ x ∈ n.primeFactors, (1 + x ^ n.factorization x) at ht
  rw [hbalance] at ht
  have hcop : Nat.Coprime 2 (q ^ 2) := by
    apply Nat.Coprime.pow_right
    exact ((Nat.prime_two.coprime_iff_not_dvd).mpr fun hd =>
      hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hd).symm)
  have hs := (hq.pow_dvd_iff_le_factorization hn).mp (hcop.symm.dvd_of_dvd_mul_left ht)
  omega

theorem reciprocal_le_source {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hq13 : 13 ≤ q) (hd : q ∣ p + 1) :
    (1 : ℚ) / p ≤ (13 / 25) * (1 / (q : ℚ)) := by
  have hpodd := hp.odd_of_ne_two hp2
  have heven : 2 ∣ p + 1 := by
    obtain ⟨k, hk⟩ := hpodd
    exact ⟨k + 1, by omega⟩
  have hcop : Nat.Coprime 2 q :=
    (Nat.prime_two.coprime_iff_not_dvd).mpr (by
      intro h
      exact (show 2 ≠ q by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h))
  have htwo : 2 * q ≤ p + 1 := Nat.le_of_dvd (by omega)
    (hcop.mul_dvd_of_dvd_of_dvd heven hd)
  have hlin : 25 * q ≤ 13 * p := by omega
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq.pos
  have hlin' : (25 : ℚ) * q ≤ 13 * p := by exact_mod_cast hlin
  calc
    (1 : ℚ) / p ≤ 13 / (25 * (q : ℚ)) := by
      apply (div_le_div_iff₀ hp' (by positivity)).mpr
      simpa using hlin'
    _ = (13 / 25) * (1 / (q : ℚ)) := by
      field_simp

theorem reciprocal_le_succ {p : ℕ} (hp : 13 ≤ p) :
    (1 : ℚ) / p ≤ (14 / 13) * (1 / ((p : ℚ) + 1)) := by
  have hp' : (13 : ℚ) ≤ p := by exact_mod_cast hp
  have hp₀ : (0 : ℚ) < p := by linarith
  calc
    (1 : ℚ) / p ≤ 14 / (13 * ((p : ℚ) + 1)) := by
      apply (div_le_div_iff₀ hp₀ (by positivity)).mpr
      linarith
    _ = (14 / 13) * (1 / ((p : ℚ) + 1)) := by
      field_simp

theorem sum_le_from_leaves {T U : Finset ℕ} (hUT : U ⊆ T) {f : ℕ → ℕ}
    (hfT : ∀ p ∈ T \ U, f p ∈ T) (hfI : Set.InjOn f (T \ U : Finset ℕ))
    (hf : ∀ p ∈ T \ U, (1 : ℚ) / p ≤ (13 / 25) * (1 / (f p : ℚ))) :
    (∑ p ∈ T, (1 : ℚ) / p) ≤ (25 / 12) * ∑ p ∈ U, (1 / (p : ℚ)) := by
  classical
  have hi : ∑ p ∈ T \ U, (1 : ℚ) / (f p : ℚ) ≤ ∑ p ∈ T, (1 : ℚ) / p := by
    rw [← Finset.sum_image (f := fun q : ℕ => (1 : ℚ) / q) hfI]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hfT)
      (fun p _ _ => by positivity)
  have hstep : ∑ p ∈ T \ U, (1 : ℚ) / p ≤
      (13 / 25) * ∑ p ∈ T, (1 : ℚ) / p := by
    calc
      _ ≤ ∑ p ∈ T \ U, (13 / 25 : ℚ) * (1 / (f p : ℚ)) := Finset.sum_le_sum hf
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hi (by norm_num)
  have hs : (∑ p ∈ T \ U, (1 : ℚ) / p) + (∑ p ∈ U, (1 : ℚ) / p) =
      ∑ p ∈ T, (1 : ℚ) / p := Finset.sum_sdiff hUT
  linarith

private def productMajorant (x : ℚ) : ℚ := ((4 + x) / (4 - x)) ^ 2

private theorem linear_le_majorant {x : ℚ} (hx4 : x < 4) :
    1 + x ≤ productMajorant x := by
  unfold productMajorant
  rw [div_pow]
  apply (le_div_iff₀ (pow_pos (sub_pos.mpr hx4) 2)).mpr
  have h := mul_nonneg (sq_nonneg x) (show 0 ≤ 8 - x by linarith)
  nlinarith only [h]

private theorem majorant_mul {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y < 4) :
    productMajorant x * productMajorant y ≤ productMajorant (x + y) := by
  have hx4 : 0 < 4 - x := by linarith
  have hy4 : 0 < 4 - y := by linarith
  have hxy4 : 0 < 4 - (x + y) := by linarith
  unfold productMajorant
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity) ?_ 2
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ (mul_pos hx4 hy4) hxy4).mpr
  have h := mul_nonneg (mul_nonneg hx hy) (add_nonneg hx hy)
  nlinarith only [h]

private theorem majorant_mono {x y : ℚ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 4) :
    productMajorant x ≤ productMajorant y := by
  have hx' : 0 < 4 - x := by linarith
  have hy' : 0 < 4 - y := by linarith
  unfold productMajorant
  apply pow_le_pow_left₀ (by positivity) ?_ 2
  apply (div_le_div_iff₀ hx' hy').mpr
  nlinarith only [hxy]

private theorem product_le_majorant (T : Finset ℕ)
    (h : (∑ p ∈ T, (1 : ℚ) / p) < 4) :
    (∏ p ∈ T, (1 + 1 / (p : ℚ))) ≤ productMajorant (∑ p ∈ T, (1 : ℚ) / p) := by
  classical
  induction T using Finset.induction_on with
  | empty => norm_num [productMajorant]
  | insert a T ha ih =>
    rw [Finset.sum_insert ha] at h ⊢
    rw [Finset.prod_insert ha]
    have h₁ : (0 : ℚ) ≤ 1 / (a : ℚ) := by positivity
    have h₂ : (0 : ℚ) ≤ ∑ p ∈ T, (1 : ℚ) / p := Finset.sum_nonneg (fun _ _ => by positivity)
    exact (mul_le_mul (linear_le_majorant (by linarith)) (ih (by linarith))
      (Finset.prod_nonneg (fun _ _ => by positivity)) (by unfold productMajorant; positivity)).trans
      (majorant_mul h₁ h₂ h)

theorem simple_product_lt {T : Finset ℕ} (h : (∑ p ∈ T, (1 : ℚ) / p) < 31 / 50) :
    (∏ p ∈ T, (1 + 1 / (p : ℚ))) < 187 / 100 := by
  have h₁ : (0 : ℚ) ≤ ∑ p ∈ T, (1 : ℚ) / p := Finset.sum_nonneg (fun _ _ => by positivity)
  exact (product_le_majorant T (by linarith)).trans_lt
    ((majorant_mono h₁ h.le (by norm_num)).trans_lt (by norm_num [productMajorant]))

end Erdos1052H3CardFour

namespace Erdos1052H3CardFour

open scoped BigOperators
private theorem prime_ge_thirteen {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hp7 : p ≠ 7) :
    13 ≤ p := by
  by_contra h
  have := hp.two_le
  have hc : p = 4 ∨ p = 7 ∨ p = 10 := by omega
  rcases hc with rfl | rfl | rfl <;> norm_num at *

private theorem support_four {m z w : ℕ} (hm : m ≠ 0) (hz : 257 ≤ z)
    (hw : 7 ≤ w) (hzw : z ≠ w)
    (hsub : m.primeFactors ⊆ {2, 5, z, w}) :
    m = 2 ^ m.factorization 2 * 5 ^ m.factorization 5 *
      z ^ m.factorization z * w ^ m.factorization w := by
  have hp : ∏ q ∈ m.primeFactors, q ^ m.factorization q =
      ∏ q ∈ ({2, 5, z, w} : Finset ℕ), q ^ m.factorization q := by
    refine Finset.prod_subset hsub ?_
    intro q _ hn
    have hzero : m.factorization q = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact hn
    simp [hzero]
  have h2 : (2 : ℕ) ∉ ({5, z, w} : Finset ℕ) := by simp; omega
  have h5 : (5 : ℕ) ∉ ({z, w} : Finset ℕ) := by simp; omega
  have hz' : z ∉ ({w} : Finset ℕ) := by simpa using hzw
  calc
    m = ∏ q ∈ m.primeFactors, q ^ m.factorization q := Nat.prod_primeFactors_pow_factorization hm
    _ = ∏ q ∈ ({2, 5, z, w} : Finset ℕ), q ^ m.factorization q := hp
    _ = _ := by
      rw [Finset.prod_insert h2, Finset.prod_insert h5, Finset.prod_insert hz', Finset.prod_singleton]
      ac_rfl

private theorem leaf_parity {p w b c e : ℕ} (hp3 : p % 3 = 1)
    (hprod : p + 1 = 2 ^ b * 5 ^ c * w ^ e) (he : e = 0 ∨ w = 7) :
    (b + c) % 2 = 1 := by
  have h5 : 5 ≡ 2 [MOD 3] := by decide
  have hw : w ^ e ≡ 1 [MOD 3] := by
    rcases he with rfl | rfl
    · rw [pow_zero]
    · simpa using (show 7 ≡ 1 [MOD 3] by decide).pow e
  have hc : p + 1 ≡ 2 ^ (b + c) [MOD 3] := by
    rw [hprod, pow_add]
    simpa using ((Nat.ModEq.refl (2 ^ b)).mul (h5.pow c)).mul hw
  have hp : (p + 1) % 3 = 2 := by omega
  by_contra ho
  have hbc : b + c = 2 * ((b + c) / 2) := by omega
  have hpow : (2 ^ (b + c)) % 3 = 1 := by
    rw [hbc, pow_mul, Nat.pow_mod]
    norm_num
  change (p + 1) % 3 = (2 ^ (b + c)) % 3 at hc
  omega

private theorem small_repeated_subset {n z : ℕ} {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h3 : ¬ 3 ∣ n) (h5 : 5 ∈ S) (hz : z ∈ S) (hz257 : 257 ≤ z) (hc : S.card ≤ 3) :
    ∃ w : ℕ, (w = 7 ∨ 11 ≤ w) ∧ z ≠ w ∧ S ⊆ {5, z, w} := by
  have hpair : ({5, z} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact h5
    · exact hz
  let R := S \ {5, z}
  have hR : R.card ≤ 1 := by
    have hcard := Finset.card_sdiff_add_card_eq_card hpair
    rw [Finset.card_pair (by omega : 5 ≠ z)] at hcard
    change R.card + 2 = S.card at hcard
    omega
  by_cases hne : R.Nonempty
  · obtain ⟨w, hw⟩ := hne
    have hwS := (Finset.mem_sdiff.mp hw).1
    have hwout := (Finset.mem_sdiff.mp hw).2
    have hw5 : w ≠ 5 := fun hh => hwout (by simp [hh])
    have hwz : w ≠ z := fun hh => hwout (by simp [hh])
    obtain ⟨hwp, hw2, hwsq⟩ := (hS w).mp hwS
    have hw3 : w ≠ 3 := by
      rintro rfl
      exact h3 ((dvd_pow_self 3 (by decide)).trans hwsq)
    have hw7 : w = 7 ∨ 11 ≤ w := by
      by_contra hh
      have hm : w < 11 := by omega
      have hlo := hwp.two_le
      interval_cases w <;> norm_num at *
    refine ⟨w, hw7, hwz.symm, ?_⟩
    intro p hp
    by_cases hpair' : p ∈ ({5, z} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpair' ⊢
      omega
    · have hpR : p ∈ R := Finset.mem_sdiff.mpr ⟨hp, hpair'⟩
      have hpw : p = w := (Finset.card_le_one.mp hR) p hpR w hw
      simp [hpw]
  · refine ⟨7, Or.inl rfl, by omega, ?_⟩
    intro p hp
    have hp' : p ∈ ({5, z} : Finset ℕ) := by
      by_contra hs
      exact hne ⟨p, Finset.mem_sdiff.mpr ⟨hp, hs⟩⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp' ⊢
    omega

private theorem repeated_product_bound {n z w : ℕ} {S : Finset ℕ}
    (hn : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hz : 257 ≤ z) (hw : 7 ≤ w) (hzw : z ≠ w) (hsub : S ⊆ {5, z, w}) :
    ∏ p ∈ S, (1 + 1 / (p : ℚ) ^ n.factorization p) ≤
      (26 / 25 : ℚ) * (66050 / 66049) * (50 / 49) := by
  let f := fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ) ^ 2
  have hb : ∏ p ∈ S, (1 + 1 / (p : ℚ) ^ n.factorization p) ≤ ∏ p ∈ S, f p := by
    refine Finset.prod_le_prod (fun _ _ => by positivity) ?_
    intro p hp
    obtain ⟨hpp, _, hpn⟩ := (hS p).mp hp
    exact factor_le_two hpp.pos ((hpp.pow_dvd_iff_le_factorization hn).mp hpn)
  have h5 : (5 : ℕ) ∉ ({z, w} : Finset ℕ) := by simp; omega
  have hz' : z ∉ ({w} : Finset ℕ) := by simpa using hzw
  have hzQ : (257 : ℚ) ≤ z := by exact_mod_cast hz
  have hwQ : (7 : ℚ) ≤ w := by exact_mod_cast hw
  have hzB : f z ≤ 66050 / 66049 := by
    have h1 : (257 : ℚ) ^ 2 ≤ (z : ℚ) ^ 2 := by gcongr
    have h2 := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 257 ^ 2) h1
    dsimp [f]
    linarith
  have hwB : f w ≤ 50 / 49 := by
    have h1 : (7 : ℚ) ^ 2 ≤ (w : ℚ) ^ 2 := by gcongr
    have h2 := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 7 ^ 2) h1
    dsimp [f]
    linarith
  calc
    _ ≤ ∏ p ∈ S, f p := hb
    _ ≤ ∏ p ∈ ({5, z, w} : Finset ℕ), f p := prod_le_of_subset_rat f hsub (fun _ _ => le_add_of_nonneg_right (by positivity))
    _ = f 5 * f z * f w := by
      rw [Finset.prod_insert h5, Finset.prod_insert hz', Finset.prod_singleton, mul_assoc]
    _ ≤ _ := by
      have hf5 : f 5 = 26 / 25 := by norm_num [f]
      rw [hf5]
      have hfw : 0 ≤ f w := by dsimp [f]; positivity
      gcongr

/-- The repeated odd-prime set has at least four members in the H3 branch. -/
theorem card_ge_four_from_products {n : ℕ} {S : Finset ℕ}
    (hn : n ≠ 0) (h2f : 2 ∈ n.primeFactors)
    (hbalance : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n)
    (hwgt : (1 + 1 / (2 : ℚ) ^ n.factorization 2) *
      ∏ q ∈ n.primeFactors.erase 2, (1 + 1 / (q : ℚ) ^ n.factorization q) = 2)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h3 : ¬ 3 ∣ n) (ha8 : n.factorization 2 % 8 = 0)
    (hsimp : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1)
    (h5 : 5 ∈ S) (h7 : n.factorization 7 ≠ 1)
    (hz : ∃ z ∈ S, z % 3 = 2 ∧ 257 ≤ z) : 4 ≤ S.card := by
  classical
  by_contra hh
  have hc : S.card ≤ 3 := by omega
  obtain ⟨z, hzS, _, hz257⟩ := hz
  obtain ⟨w, hw, hzw, hsub⟩ := small_repeated_subset hS h3 h5 hzS hz257 hc
  have hw7 : 7 ≤ w := by omega
  let V := n.primeFactors.erase 2
  let T := V \ S
  let U := T.filter (fun p => ¬ ∃ q ∈ T, q ∣ p + 1)
  have hST : S ⊆ V := by
    intro p hp
    obtain ⟨hpp, hp2, hpn⟩ := (hS p).mp hp
    exact Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr
      ⟨hpp, (dvd_pow_self p (by decide)).trans hpn, hn⟩⟩
  have hT : ∀ p ∈ T, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1 := by
    intro p hp
    obtain ⟨hpV, hpS⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hpV
    have hp1 := fact_pos hpf
    have hpp := Nat.prime_of_mem_primeFactors hpf
    have hlt : ¬ 2 ≤ n.factorization p := by
      intro he
      exact hpS ((hS p).mpr ⟨hpp, hp2, (hpp.pow_dvd_iff_le_factorization hn).mpr he⟩)
    exact ⟨hpf, hp2, by omega⟩
  have hT13 : ∀ p ∈ T, 13 ≤ p := by
    intro p hp
    obtain ⟨hpf, hp2, hp1⟩ := hT p hp
    exact prime_ge_thirteen (Nat.prime_of_mem_primeFactors hpf) (hsimp p hpf hp2 hp1)
      (fun e => h7 (e ▸ hp1))
  have hUT : U ⊆ T := Finset.filter_subset _ _
  have hnonleaf : ∀ p ∈ T \ U, ∃ q ∈ T, q ∣ p + 1 := by
    intro p hp
    by_contra hn
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1, hn⟩)
  have hchoice : ∀ p, ∃ q, p ∈ T \ U → q ∈ T ∧ q ∣ p + 1 := by
    intro p
    by_cases hp : p ∈ T \ U
    · obtain ⟨q, hq, hqd⟩ := hnonleaf p hp
      exact ⟨q, fun _ => ⟨hq, hqd⟩⟩
    · exact ⟨0, fun hh => (hp hh).elim⟩
  choose f hf using hchoice
  have hinj : Set.InjOn f (↑(T \ U) : Set ℕ) := by
    intro p hp r hr heq
    change p ∈ T \ U at hp
    change r ∈ T \ U at hr
    obtain ⟨hpf, _, hp1⟩ := hT p (Finset.mem_sdiff.mp hp).1
    obtain ⟨hrf, _, hr1⟩ := hT r (Finset.mem_sdiff.mp hr).1
    obtain ⟨hqf, hq2, hq1⟩ := hT (f p) (hf p hp).1
    exact simple_source_unique hn hbalance hpf hrf hp1 hr1 (Nat.prime_of_mem_primeFactors hqf) hq2 hq1
      (hf p hp).2 (by rw [heq]; exact (hf r hr).2)
  have hsum := sum_le_from_leaves hUT (fun p hp => (hf p hp).1) hinj (fun p hp => by
    obtain ⟨hpf, hp2, _⟩ := hT p (Finset.mem_sdiff.mp hp).1
    obtain ⟨hqf, _, _⟩ := hT (f p) (hf p hp).1
    exact reciprocal_le_source (Nat.prime_of_mem_primeFactors hpf) hp2
      (Nat.prime_of_mem_primeFactors hqf) (hT13 _ (hf p hp).1) (hf p hp).2)
  let b := fun p : ℕ => (p + 1).factorization 2
  let c := fun p : ℕ => (p + 1).factorization 5
  let d := fun p : ℕ => (p + 1).factorization z
  let e := fun p : ℕ => (p + 1).factorization w
  have hleaf : ∀ p ∈ U, p + 1 = 2 ^ b p * 5 ^ c p * z ^ d p * w ^ e p := by
    intro p hp
    obtain ⟨hpT, hpn⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpf, _, hp1⟩ := hT p hpT
    apply support_four (by omega) hz257 hw7 hzw
    intro q hq
    by_cases hq2 : q = 2
    · simp [hq2]
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hqn := dvd_n_of_dvd_component hbalance hpf hqp hq2 (by simpa [hp1, add_comm] using hqd)
    have hqV : q ∈ V := Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hqp, hqn, hn⟩⟩
    have hqS : q ∈ S := by
      by_contra hs
      exact hpn ⟨q, Finset.mem_sdiff.mpr ⟨hqV, hs⟩, hqd⟩
    have hq3 := hsub hqS
    simp only [Finset.mem_insert] at hq3 ⊢
    exact Or.inr hq3
  have hb : ∀ p ∈ U, 1 ≤ b p := by
    intro p hp
    obtain ⟨hpf, hp2, _⟩ := hT p (hUT hp)
    have ho := (Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2
    apply (Nat.prime_two.pow_dvd_iff_le_factorization (show p + 1 ≠ 0 by omega)).mp
    obtain ⟨i, hi⟩ := ho
    exact ⟨i + 1, by omega⟩
  have hodd : ∀ p ∈ U, d p = 0 → (e p = 0 ∨ w = 7) → (b p + c p) % 2 = 1 := by
    intro p hp hd he
    obtain ⟨hpf, hp2, hp1⟩ := hT p (hUT hp)
    exact leaf_parity (hsimp p hpf hp2 hp1) (by simpa [hd] using hleaf p hp) he
  have hL := leaf_sum_bound hz257 hw hleaf hb (fun p hp => hT13 p (hUT hp)) hodd
  have hshift : ∑ p ∈ U, (1 : ℚ) / p ≤
      (14 / 13) * ∑ p ∈ U, 1 / ((p : ℚ) + 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p hp => reciprocal_le_succ (hT13 p (hUT hp))
  have hL' := mul_le_mul_of_nonneg_left hL (by norm_num : (0 : ℚ) ≤ 14 / 13)
  have hW : (∑ p ∈ T, (1 : ℚ) / p) < 31 / 50 := by linarith
  have hP := (simple_product_lt hW).le
  have hR := repeated_product_bound hn hS hz257 hw7 hzw hsub
  have h2pos := fact_pos h2f
  have h2exp : 8 ≤ n.factorization 2 := by
    omega
  have h2B : (1 + 1 / (2 : ℚ) ^ n.factorization 2) ≤ 257 / 256 := by
    have hpow : (2 : ℚ) ^ 8 ≤ (2 : ℚ) ^ n.factorization 2 := pow_le_pow_right₀ (by norm_num) h2exp
    have hh := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2 ^ 8) hpow
    linarith
  let weight := fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ) ^ n.factorization p
  have hweight : (1 + 1 / (2 : ℚ) ^ n.factorization 2) *
      ((∏ p ∈ T, (1 + 1 / (p : ℚ))) * ∏ p ∈ S, weight p) = 2 := by
    have hprodT : ∏ p ∈ T, (1 + 1 / (p : ℚ)) = ∏ p ∈ T, weight p := by
      apply Finset.prod_congr rfl
      intro p hp
      simp [weight, (hT p hp).2.2]
    rw [hprodT, Finset.prod_sdiff hST]
    exact hwgt
  have hAll : (1 + 1 / (2 : ℚ) ^ n.factorization 2) *
      ((∏ p ∈ T, (1 + 1 / (p : ℚ))) * ∏ p ∈ S, weight p) ≤
        (257 / 256 : ℚ) * ((187 / 100) * ((26 / 25) * (66050 / 66049) * (50 / 49))) := by
    have hR' : ∏ p ∈ S, weight p ≤ _ := hR
    have hR0 : 0 ≤ ∏ p ∈ S, weight p := Finset.prod_nonneg (fun p _ => by dsimp [weight]; positivity)
    have hP0 : (0 : ℚ) ≤ ∏ p ∈ T, (1 + 1 / (p : ℚ)) := Finset.prod_nonneg (fun _ _ => by positivity)
    gcongr
  rw [hweight] at hAll
  norm_num at hAll

end Erdos1052H3CardFour

#print axioms Erdos1052H3CardFour.card_ge_four_from_products
