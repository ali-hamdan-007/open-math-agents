import Groups
import Leaf
import RemainingReplay

open scoped BigOperators

namespace FermatEnum

/-- Potential terminal primes can be inspected using only the known support,
the current lower bound, and the unused ternary budget. -/
def nodeRootEligible (K : Finset ℕ) (lower remaining q : ℕ) : Prop :=
  let a := (q + 1).factorization 2
  let b := (q + 1).factorization 3
  let U := ordinaryFactors (q + 1)
  q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ K ∧ lower ≤ q ∧ q < 2 ^ 96 ∧
    1 ≤ a ∧ b ≤ remaining ∧ U ⊆ holes K ∧
      q + 1 = 2 ^ a * 3 ^ b * ∏ p ∈ U, p

private def rootCap (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 1)

private theorem rootCap_ge_one {q : ℕ} (hq : 2 ≤ q) : 1 ≤ rootCap q := by
  have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hq
  unfold rootCap
  exact (le_div_iff₀ (by linarith)).mpr (by linarith)

private theorem rootCap_loss (q : ℕ) :
    1 - 1 / rootCap q = 2 / ((q : ℚ) + 1) := by
  unfold rootCap
  rw [one_div_div]
  have hq : (0 : ℚ) < (q : ℚ) + 1 := by positivity
  field_simp
  ring

/-- A checker may certify bounds on every eligible terminal independently of
the actual extension. Each available hole is charged at most once, each paid
terminal consumes at least one remaining unit, and the pure roots share an
aggregate allowance. -/
theorem node_bounded_prune (S K : Finset ℕ) (lower budget num den : ℕ)
    (holeCap pureCap : ℕ → ℕ) (paidCap pureAllowance : ℕ)
    (hK : K ⊆ S)
    (hprime : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (hclosed : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ S, p ∣ q + 1 → p ∈ S)
    (huniq : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ S, ∀ q' ∈ S,
      p ∣ q + 1 → p ∣ q' + 1 → q = q')
    (hsq : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ S, ¬p * p ∣ q + 1)
    (hcost : (∑ q ∈ S, (q + 1).factorization 3) ≤ budget)
    (hunknown : ∀ q ∈ S \ K, lower ≤ q ∧ q < 2 ^ 96)
    (hden : 0 < den) :
    let remaining := budget - ∑ q ∈ K, (q + 1).factorization 3
    let total := (∑ p ∈ holes K, holeCap p) + remaining * paidCap + pureAllowance
    (∀ q, nodeRootEligible K lower remaining q → (ordinaryFactors (q + 1)).Nonempty →
      2 / ((q : ℚ) + 1) ≤ (holeCap (leastBottomHole q) : ℚ) / (2 ^ 150 : ℕ)) →
    (∀ q, nodeRootEligible K lower remaining q → ordinaryFactors (q + 1) = ∅ →
      0 < (q + 1).factorization 3 →
      2 / ((q : ℚ) + 1) ≤ (paidCap : ℚ) / (2 ^ 150 : ℕ)) →
    (∀ q, nodeRootEligible K lower remaining q → ordinaryFactors (q + 1) = ∅ →
      (q + 1).factorization 3 = 0 →
      2 / ((q : ℚ) + 1) ≤ (pureCap q : ℚ) / (2 ^ 150 : ℕ)) →
    (∀ P : Finset ℕ, (∀ q ∈ P, nodeRootEligible K lower remaining q ∧
      ordinaryFactors (q + 1) = ∅ ∧ (q + 1).factorization 3 = 0) →
      (∑ q ∈ P, pureCap q) ≤ pureAllowance) →
    num * 2 ^ 79 * 2 ^ 150 < den * (243 * 2 ^ 72 - 1) * (2 ^ 150 - total) →
    ((num : ℚ) / den) * (∏ q ∈ S \ K, (1 + 1 / (q : ℚ))) <
      243 / 128 - 1 / 2 ^ 79 := by
  classical
  dsimp only
  intro hHole hPaid hPure hAllowance hprune
  let remaining := budget - ∑ q ∈ K, (q + 1).factorization 3
  let total := (∑ p ∈ holes K, holeCap p) + remaining * paidCap + pureAllowance
  let tail : ℚ := ∏ q ∈ S \ K, (1 + 1 / (q : ℚ))
  obtain ⟨B, hB, hroot, hbound⟩ := remaining_product_le_bottoms S K hprime hclosed huniq
  have hchildren (q : ℕ) (hq : q ∈ B) := (hroot q (hB hq)).mp hq
  have heligible (q : ℕ) (hq : q ∈ B) : nodeRootEligible K lower remaining q := by
    obtain ⟨hqS, hqK⟩ := Finset.mem_sdiff.mp (hB hq)
    obtain ⟨hp, hp2, hp3⟩ := hprime q hqS
    obtain ⟨hLower, hUpper⟩ := hunknown q (hB hq)
    obtain ⟨ha, hb, hU, he⟩ := unknown_shape_of_children_known S K q budget hK hqS hqK
      (hchildren q hq) hprime huniq hsq hcost
    exact ⟨hp, hp2, hp3, hqK, hLower, hUpper, ha, hb, hU, he⟩
  obtain ⟨hImage, hInj, hPaidCount, _, _⟩ :=
    terminal_group_bounds S K B budget hK hB hchildren hprime huniq hsq hcost
  have hHoleSum : (∑ q ∈ holeBottoms B, holeCap (leastBottomHole q)) ≤
      ∑ p ∈ holes K, holeCap p := by
    rw [← Finset.sum_image (fun _ hq _ hq' he => hInj hq hq' he)]
    exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hImage)
  have hPaidSum : (∑ _q ∈ paidBottoms B, paidCap) ≤ remaining * paidCap := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact Nat.mul_le_mul_right paidCap hPaidCount
  have hPureSum : (∑ q ∈ pureBottoms B, pureCap q) ≤ pureAllowance := by
    apply hAllowance
    intro q hq
    obtain ⟨hb, hord, hz⟩ := Finset.mem_filter.mp hq
    exact ⟨heligible q hb, hord, hz⟩
  let units (q : ℕ) := if q ∈ holeBottoms B then holeCap (leastBottomHole q)
    else if q ∈ paidBottoms B then paidCap else pureCap q
  obtain ⟨hUnion, hHP, hHN, hPN⟩ := bottom_partition B
  have hRound : ∀ q ∈ B, 2 / ((q : ℚ) + 1) ≤ (units q : ℚ) / (2 ^ 150 : ℕ) := by
    intro q hq
    have hu : q ∈ holeBottoms B ∪ paidBottoms B ∪ pureBottoms B := by rw [hUnion]; exact hq
    rcases Finset.mem_union.mp hu with hLP | hPureMem
    · rcases Finset.mem_union.mp hLP with hH | hP
      · simpa [units, hH] using hHole q (heligible q hq) (Finset.mem_filter.mp hH).2
      · have hnH : q ∉ holeBottoms B := fun h => Finset.disjoint_left.mp hHP h hP
        obtain ⟨_, hord, hpos⟩ := Finset.mem_filter.mp hP
        simpa [units, hnH, hP] using hPaid q (heligible q hq) hord hpos
    · have hnH : q ∉ holeBottoms B := fun h => Finset.disjoint_left.mp hHN h hPureMem
      have hnP : q ∉ paidBottoms B := fun h => Finset.disjoint_left.mp hPN h hPureMem
      obtain ⟨_, hord, hz⟩ := Finset.mem_filter.mp hPureMem
      simpa [units, hnH, hnP] using hPure q (heligible q hq) hord hz
  have htotal : (∑ q ∈ B, units q) ≤ total := by
    have hd : Disjoint (holeBottoms B ∪ paidBottoms B) (pureBottoms B) :=
      Finset.disjoint_union_left.mpr ⟨hHN, hPN⟩
    have hH : (∑ q ∈ holeBottoms B, units q) = ∑ q ∈ holeBottoms B, holeCap (leastBottomHole q) := by
      exact Finset.sum_congr rfl (fun q hq => by simp [units, hq])
    have hP : (∑ q ∈ paidBottoms B, units q) = ∑ _q ∈ paidBottoms B, paidCap := by
      apply Finset.sum_congr rfl
      intro q hq
      have hn : q ∉ holeBottoms B := fun hh => Finset.disjoint_left.mp hHP hh hq
      simp [units, hn, hq]
    have hN : (∑ q ∈ pureBottoms B, units q) = ∑ q ∈ pureBottoms B, pureCap q := by
      apply Finset.sum_congr rfl
      intro q hq
      have hnH : q ∉ holeBottoms B := fun hh => Finset.disjoint_left.mp hHN hh hq
      have hnP : q ∉ paidBottoms B := fun hp => Finset.disjoint_left.mp hPN hp hq
      simp [units, hnH, hnP]
    rw [← hUnion, Finset.sum_union hd, Finset.sum_union hHP, hH, hP, hN]
    exact Nat.add_le_add (Nat.add_le_add hHoleSum hPaidSum) hPureSum
  have hCapLoss := quantized_loss B rootCap (fun q => 2 / ((q : ℚ) + 1)) units
    (2 ^ 150) total (by decide)
    (fun q hq => rootCap_ge_one ((hprime q (Finset.mem_sdiff.mp (hB hq)).1).1.two_le))
    (fun q _ => (rootCap_loss q).le) hRound htotal
  have htail : 0 < tail := by
    apply Finset.prod_pos
    intro q _
    exact zero_lt_one.trans_le (le_add_of_nonneg_right (by positivity))
  have hcomp : 1 - 1 / tail ≤ 1 - 1 / (∏ q ∈ B, rootCap q) :=
    sub_le_sub_left (one_div_le_one_div_of_le htail hbound) _
  exact bounded_prune num den total tail hden htail (hcomp.trans hCapLoss) hprune

end FermatEnum

#print axioms FermatEnum.node_bounded_prune
