import Next
import Mathlib.Data.Finset.Max

open scoped BigOperators

namespace FermatEnum

def holeBottoms (B : Finset ℕ) : Finset ℕ :=
  B.filter (fun n => (ordinaryFactors (n+1)).Nonempty)

def paidBottoms (B : Finset ℕ) : Finset ℕ :=
  B.filter (fun n => ordinaryFactors (n+1) = ∅ ∧ 0 < (n+1).factorization 3)

def pureBottoms (B : Finset ℕ) : Finset ℕ :=
  B.filter (fun n => ordinaryFactors (n+1) = ∅ ∧ (n+1).factorization 3 = 0)

def leastBottomHole (n : ℕ) : ℕ :=
  if h : (ordinaryFactors (n+1)).Nonempty then (ordinaryFactors (n+1)).min' h else 0

theorem bottom_partition (B : Finset ℕ) :
    holeBottoms B ∪ paidBottoms B ∪ pureBottoms B = B ∧
    Disjoint (holeBottoms B) (paidBottoms B) ∧
    Disjoint (holeBottoms B) (pureBottoms B) ∧
    Disjoint (paidBottoms B) (pureBottoms B) := by
  classical
  constructor
  · ext n
    simp only [holeBottoms, paidBottoms, pureBottoms, Finset.mem_union, Finset.mem_filter,
      Finset.nonempty_iff_ne_empty]
    by_cases h : ordinaryFactors (n+1) = ∅
    · by_cases hz : (n+1).factorization 3 = 0
      · simp [h,hz]
      · simp [h,hz,Nat.pos_of_ne_zero hz]
    · simp [h]
  · simp only [Finset.disjoint_left, holeBottoms, paidBottoms, pureBottoms,
      Finset.mem_filter, Finset.nonempty_iff_ne_empty]
    grind

theorem leastBottomHole_spec {B : Finset ℕ} {n : ℕ} (hn : n ∈ holeBottoms B) :
    leastBottomHole n ∈ ordinaryFactors (n+1) ∧
    ∀ c ∈ ordinaryFactors (n+1), leastBottomHole n ≤ c := by
  have h := (Finset.mem_filter.mp hn).2
  simp only [leastBottomHole, dif_pos h]
  exact ⟨Finset.min'_mem _ _, fun c hc => Finset.min'_le _ c hc⟩

/-- Only children of bottoms must be known. The supply, cost, and squarefreeness
hypotheses are taken on the actual support. -/
theorem terminal_group_bounds (S K B : Finset ℕ) (budget : ℕ)
    (hK : K ⊆ S) (hB : B ⊆ S \ K)
    (hchildren : ∀ n ∈ B, ordinaryFactors (n+1) ⊆ K)
    (hprime : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (huniq : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ S, ∀ q' ∈ S,
      p ∣ q+1 → p ∣ q'+1 → q=q')
    (hsq : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ S, ¬p*p ∣ q+1)
    (hcost : (∑ q ∈ S, (q+1).factorization 3) ≤ budget) :
    (∀ n ∈ holeBottoms B, leastBottomHole n ∈ holes K) ∧
    Set.InjOn leastBottomHole (↑(holeBottoms B) : Set ℕ) ∧
    (paidBottoms B).card ≤ budget - (∑ q ∈ K, (q+1).factorization 3) ∧
    (∀ n ∈ pureBottoms B, n+1 = 2^((n+1).factorization 2)) ∧
    Set.InjOn (fun n : ℕ => (n+1).factorization 2) (↑(pureBottoms B) : Set ℕ) := by
  classical
  have shape (n : ℕ) (hn : n ∈ B) :=
    unknown_shape_of_children_known S K n budget hK (Finset.mem_sdiff.mp (hB hn)).1
      (Finset.mem_sdiff.mp (hB hn)).2 (hchildren n hn) hprime huniq hsq hcost
  have pure (n : ℕ) (hn : n ∈ pureBottoms B) : n+1 = 2^((n+1).factorization 2) := by
    obtain ⟨hm,hU,hz⟩ := Finset.mem_filter.mp hn
    have heq := (shape n hm).2.2.2
    simpa [hU,hz] using heq
  refine ⟨?_, ?_, ?_, pure, ?_⟩
  · intro n hn
    exact (shape n (Finset.mem_filter.mp hn).1).2.2.1 (leastBottomHole_spec hn).1
  · intro n hn m hm heq
    have ha := mem_ordinaryFactors.mp (leastBottomHole_spec hn).1
    have hb := mem_ordinaryFactors.mp (leastBottomHole_spec hm).1
    exact huniq _ ha.1 ha.2.2.2.1 ha.2.2.2.2 n (Finset.mem_sdiff.mp
      (hB (Finset.mem_filter.mp hn).1)).1 m (Finset.mem_sdiff.mp
      (hB (Finset.mem_filter.mp hm).1)).1 ha.2.1 (heq ▸ hb.2.1)
  · have hsub : paidBottoms B ⊆ S \ K := fun _ h => hB (Finset.mem_filter.mp h).1
    have hcount : (paidBottoms B).card ≤ ∑ q ∈ paidBottoms B, (q+1).factorization 3 := by
      simpa using Finset.sum_le_sum (s := paidBottoms B) (f := fun _ => 1)
        (g := fun q => (q+1).factorization 3) (fun _ h => (Finset.mem_filter.mp h).2.2)
    have hle := Finset.sum_le_sum_of_subset (f := fun q => (q+1).factorization 3) hsub
    have hadd := Finset.sum_sdiff (f := fun q => (q+1).factorization 3) hK
    omega
  · intro n hn m hm heq
    have hn' := pure n hn
    have hm' := pure m hm
    change (n+1).factorization 2 = (m+1).factorization 2 at heq
    rw [heq] at hn'
    omega

end FermatEnum

#print axioms FermatEnum.bottom_partition
#print axioms FermatEnum.terminal_group_bounds
