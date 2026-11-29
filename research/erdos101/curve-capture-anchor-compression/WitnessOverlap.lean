import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

open scoped BigOperators

namespace Erdos101CurveCapture

private lemma large_overlap_shares_pair {A I : Type*} [DecidableEq A]
    (F : Finset I) (w : I → Finset A) (pairs : I → Finset (Finset A))
    (hcard : ∀ i ∈ F, (pairs i).card = 4)
    (htwo : ∀ i ∈ F, ∀ e ∈ pairs i, e.card = 2)
    (hcover : ∀ i ∈ F, w i = (pairs i).biUnion id)
    (hstable : ∀ i ∈ F, ∀ j ∈ F, ∀ e ∈ pairs i, e ⊆ w j → e ∈ pairs j)
    {i j : I} (hi : i ∈ F) (hj : j ∈ F) (hover : 5 ≤ (w i ∩ w j).card) :
    ∃ e ∈ pairs i, e ∈ pairs j := by
  classical
  by_contra! hnone
  have hpart : ∀ e ∈ pairs i, (e ∩ w j).card ≤ 1 := by
    intro e he
    have hsub : e ∩ w j ⊆ e := Finset.inter_subset_left
    have hc := Finset.card_le_card hsub
    have hs : (e ∩ w j).card ≠ e.card := by
      intro heq
      have heqset : e ∩ w j = e := Finset.eq_of_subset_of_card_le hsub (le_of_eq heq.symm)
      have hsub' : e ⊆ w j := by
        rw [← heqset]
        exact Finset.inter_subset_right
      exact hnone e he (hstable i hi j hj e he hsub')
    have ht := htwo i hi e he
    omega
  have hsub : w i ∩ w j ⊆ (pairs i).biUnion (fun e => e ∩ w j) := by
    intro a ha
    obtain ⟨hai, haj⟩ := Finset.mem_inter.mp ha
    rw [hcover i hi] at hai
    obtain ⟨e, he, hae⟩ := Finset.mem_biUnion.mp hai
    exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_inter.mpr ⟨hae, haj⟩⟩
  have hbound := (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le_card_mul (pairs i) (fun e => e ∩ w j) 1 hpart)
  rw [hcard i hi] at hbound
  omega

/-- Each witness is a union of four pairs. Their role labels ensure that a
    generating pair found wholly inside a second witness is still a generating
    pair there. The two frequency estimates then control witness overlaps. -/
theorem overlap_counts {A I : Type*} [DecidableEq A] [DecidableEq I]
    (F : Finset I) (w : I → Finset A) (pairs : I → Finset (Finset A)) (m : ℕ)
    (hwcard : ∀ i ∈ F, (w i).card = 8)
    (hcard : ∀ i ∈ F, (pairs i).card = 4)
    (htwo : ∀ i ∈ F, ∀ e ∈ pairs i, e.card = 2)
    (hcover : ∀ i ∈ F, w i = (pairs i).biUnion id)
    (hstable : ∀ i ∈ F, ∀ j ∈ F, ∀ e ∈ pairs i, e ⊆ w j → e ∈ pairs j)
    (hrare : ∀ a, (F.filter fun j => a ∈ w j).card ≤ 2 * m)
    (hpairRare : ∀ e, (F.filter fun j => e ∈ pairs j).card ≤ 2)
    {i : I} (hi : i ∈ F) :
    (F.filter fun j => (w i ∩ w j).Nonempty).card ≤ 16 * m ∧
    (F.filter fun j => 5 ≤ (w i ∩ w j).card).card ≤ 8 := by
  classical
  constructor
  · let g (a : A) := F.filter fun j => a ∈ w j
    have hs : (F.filter fun j => (w i ∩ w j).Nonempty) ⊆ (w i).biUnion g := by
      intro j hj
      obtain ⟨hjF, a, ha⟩ := Finset.mem_filter.mp hj
      obtain ⟨hai, haj⟩ := Finset.mem_inter.mp ha
      exact Finset.mem_biUnion.mpr ⟨a, hai, Finset.mem_filter.mpr ⟨hjF, haj⟩⟩
    calc
      _ ≤ ((w i).biUnion g).card := Finset.card_le_card hs
      _ ≤ (w i).card * (2 * m) :=
        Finset.card_biUnion_le_card_mul _ g _ (fun a _ => hrare a)
      _ = 16 * m := by rw [hwcard i hi]; omega
  · let g (e : Finset A) := F.filter fun j => e ∈ pairs j
    have hs : (F.filter fun j => 5 ≤ (w i ∩ w j).card) ⊆ (pairs i).biUnion g := by
      intro j hj
      obtain ⟨hjF, hj5⟩ := Finset.mem_filter.mp hj
      obtain ⟨e, hei, hej⟩ :=
        large_overlap_shares_pair F w pairs hcard htwo hcover hstable hi hjF hj5
      exact Finset.mem_biUnion.mpr ⟨e, hei, Finset.mem_filter.mpr ⟨hjF, hej⟩⟩
    calc
      _ ≤ ((pairs i).biUnion g).card := Finset.card_le_card hs
      _ ≤ (pairs i).card * 2 :=
        Finset.card_biUnion_le_card_mul _ g _ (fun e _ => hpairRare e)
      _ = 8 := by rw [hcard i hi]

/-- Finite covariance sum for eight-element witnesses. For an independent
    Bernoulli sample with inclusion probability q, the summand is the
    covariance of the two containment indicators. -/
theorem covariance_bound {A I : Type*} [DecidableEq A]
    (F : Finset I) (w : I → Finset A) (m : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hwcard : ∀ i ∈ F, (w i).card = 8)
    (hsmall : ∀ i ∈ F, (F.filter fun j => (w i ∩ w j).Nonempty).card ≤ 16 * m)
    (hlarge : ∀ i ∈ F, (F.filter fun j => 5 ≤ (w i ∩ w j).card).card ≤ 8) :
    (∑ i ∈ F, ∑ j ∈ F, (q ^ (w i ∪ w j).card - q ^ 16)) ≤
      (F.card : ℝ) * ((16 * (m : ℝ)) * q ^ 12 + 8 * q ^ 8) := by
  classical
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i hi
  let S := F.filter fun j => (w i ∩ w j).Nonempty ∧ (w i ∩ w j).card ≤ 4
  let T := F.filter fun j => 5 ≤ (w i ∩ w j).card
  have hsSub : S ⊆ F.filter (fun j => (w i ∩ w j).Nonempty) := by
    intro j hj
    obtain ⟨hjF, hjS, _⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hjF, hjS⟩
  have hs : S.card ≤ 16 * m := (Finset.card_le_card hsSub).trans (hsmall i hi)
  have ht : T.card ≤ 8 := hlarge i hi
  have hterm (j : I) (hj : j ∈ F) :
      q ^ (w i ∪ w j).card - q ^ 16 ≤
        (if (w i ∩ w j).Nonempty ∧ (w i ∩ w j).card ≤ 4 then q ^ 12 else 0) +
        (if 5 ≤ (w i ∩ w j).card then q ^ 8 else 0) := by
    have hcounts := Finset.card_union_add_card_inter (w i) (w j)
    rw [hwcard i hi, hwcard j hj] at hcounts
    by_cases hnon : (w i ∩ w j).Nonempty
    · by_cases hle : (w i ∩ w j).card ≤ 4
      · have hn : ¬ 5 ≤ (w i ∩ w j).card := by omega
        simp only [hnon, hle, hn, and_self, if_true, if_false, add_zero]
        have hpow := pow_le_pow_of_le_one hq0 hq1 (show 12 ≤ (w i ∪ w j).card by omega)
        exact (sub_le_self _ (pow_nonneg hq0 _)).trans hpow
      · have hn : 5 ≤ (w i ∩ w j).card := by omega
        simp only [hnon, hle, hn, and_false, if_true, if_false, zero_add]
        have hsubset : w i ⊆ w i ∪ w j := Finset.subset_union_left
        have hcu : 8 ≤ (w i ∪ w j).card := by
          simpa only [hwcard i hi] using Finset.card_le_card hsubset
        exact (sub_le_self _ (pow_nonneg hq0 _)).trans (pow_le_pow_of_le_one hq0 hq1 hcu)
    · have hz : (w i ∩ w j).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hnon)
      have hu : (w i ∪ w j).card = 16 := by omega
      simp [hz, hu, hnon]
  calc
    _ ≤ ∑ j ∈ F,
        ((if (w i ∩ w j).Nonempty ∧ (w i ∩ w j).card ≤ 4 then q ^ 12 else 0) +
          (if 5 ≤ (w i ∩ w j).card then q ^ 8 else 0)) := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * q ^ 12 + (T.card : ℝ) * q ^ 8 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
      simp [S, T, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (16 * (m : ℝ)) * q ^ 12 + 8 * q ^ 8 := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (pow_nonneg hq0 _)
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (pow_nonneg hq0 _)

#print axioms overlap_counts
#print axioms covariance_bound

end Erdos101CurveCapture
