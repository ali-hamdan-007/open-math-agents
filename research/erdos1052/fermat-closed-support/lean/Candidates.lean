import Next
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

open scoped BigOperators

namespace FermatEnum

/-- A proposed unknown prime, its ternary cost, and the holes it would consume. -/
structure Candidate where
  value : ℕ
  cost : ℕ
  children : Finset ℕ
  deriving DecidableEq

def candidate (U : Finset ℕ) (a b : ℕ) : Candidate :=
  ⟨2 ^ a * 3 ^ b * (∏ p ∈ U, p) - 1, b, U⟩

/-- All successor shapes in the requested window. Composite values may be
retained, allowing a sound filter to be chosen independently. -/
def candidates (K : Finset ℕ) (budget lower cutoff : ℕ) : Finset Candidate :=
  ((holes K).powerset.biUnion fun U =>
    (Finset.range (cutoff + 1).log2).biUnion fun exponent =>
      (Finset.range (budget + 1)).image (candidate U (exponent + 1))).filter
    (fun row => lower ≤ row.value ∧ row.value ≤ cutoff ∧ row.value ∉ K)

theorem mem_candidates_iff {K : Finset ℕ} {budget lower cutoff : ℕ} {row : Candidate} :
    row ∈ candidates K budget lower cutoff ↔
      (∃ a : ℕ, 1 ≤ a ∧ a ≤ (cutoff + 1).log2 ∧
        row.cost ≤ budget ∧ row.children ⊆ holes K ∧
        row.value = 2 ^ a * 3 ^ row.cost * (∏ p ∈ row.children, p) - 1) ∧
        lower ≤ row.value ∧ row.value ≤ cutoff ∧ row.value ∉ K := by
  unfold candidates
  rw [Finset.mem_filter]
  simp only [Finset.mem_biUnion, Finset.mem_powerset, Finset.mem_range, Finset.mem_image]
  apply and_congr_left'
  constructor
  · rintro ⟨U, hU, a, ha, b, hb, rfl⟩
    exact ⟨a + 1, by omega, by omega, by simpa [candidate] using Nat.le_of_lt_succ hb, hU, rfl⟩
  · rintro ⟨a, ha1, ha, hb, hU, hi⟩
    refine ⟨row.children, hU, a-1, by omega, row.cost, by omega, ?_⟩
    have ha' : a - 1 + 1 = a := by omega
    cases row
    simp_all [candidate]

/-- A verified successor shape occurs in the finite executable enumeration. -/
theorem candidate_mem_of_shape {K : Finset ℕ} {budget lower cutoff n a b : ℕ}
    {U : Finset ℕ}
    (ha : 1 ≤ a) (hb : b ≤ budget) (hU : U ⊆ holes K)
    (hprod : 0 < ∏ p ∈ U, p)
    (hshape : n + 1 = 2 ^ a * 3 ^ b * ∏ p ∈ U, p)
    (hnK : n ∉ K) (hl : lower ≤ n) (hc : n ≤ cutoff) :
    (⟨n,b,U⟩ : Candidate) ∈ candidates K budget lower cutoff := by
  have hbpow : 0 < 3 ^ b := Nat.pow_pos (by decide : 0 < 3)
  have hm : 1 ≤ 3 ^ b * ∏ p ∈ U, p := Nat.mul_pos hbpow hprod
  have hpow : 2 ^ a ≤ n + 1 := by
    rw [hshape, Nat.mul_assoc]
    simpa using Nat.mul_le_mul_left (2 ^ a) hm
  have hamax : a ≤ (cutoff + 1).log2 :=
    (Nat.le_log2 (Nat.succ_ne_zero _)).mpr (hpow.trans (Nat.add_le_add_right hc 1))
  have hn : n = 2 ^ a * 3 ^ b * (∏ p ∈ U, p) - 1 := by omega
  exact mem_candidates_iff.mpr ⟨⟨a, ha, hamax, hb, hU, hn⟩, hl, hc, hnK⟩

/-- Completeness for any unknown chain bottom, including ones that are larger
than the first unknown prime. -/
theorem unknown_mem_candidates {S K : Finset ℕ} {n budget lower cutoff : ℕ}
    (hK : K ⊆ S) (hn : n ∈ S) (hnK : n ∉ K) (hchildren : ordinaryFactors (n + 1) ⊆ K)
    (hprime : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (huniq : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ S, ∀ q' ∈ S,
      p ∣ q + 1 → p ∣ q' + 1 → q = q')
    (hsq : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ S, ¬p * p ∣ q + 1)
    (hcost : (∑ q ∈ S, (q + 1).factorization 3) ≤ budget)
    (hl : lower ≤ n) (hc : n ≤ cutoff) :
    (⟨n, (n + 1).factorization 3, ordinaryFactors (n + 1)⟩ : Candidate) ∈
      candidates K (budget - ∑ q ∈ K, (q + 1).factorization 3) lower cutoff := by
  obtain ⟨ha, hb, hU, hshape⟩ :=
    unknown_shape_of_children_known S K n budget hK hn hnK hchildren hprime huniq hsq hcost
  exact candidate_mem_of_shape ha hb hU
    (Finset.prod_pos fun p hp => (mem_ordinaryFactors.mp hp).1.pos) hshape hnK hl hc

/-- Completeness for the least unknown prime. -/
theorem least_unknown_mem_candidates {S K : Finset ℕ} {n budget lower cutoff : ℕ}
    (hK : K ⊆ S) (hn : n ∈ S) (hnK : n ∉ K)
    (hmin : ∀ p ∈ S, p < n → p ∈ K)
    (hprime : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (hclosed : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ S, p ∣ q + 1 → p ∈ S)
    (huniq : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ S, ∀ q' ∈ S,
      p ∣ q + 1 → p ∣ q' + 1 → q = q')
    (hsq : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ S, ¬p * p ∣ q + 1)
    (hcost : (∑ q ∈ S, (q + 1).factorization 3) ≤ budget)
    (hl : lower ≤ n) (hc : n ≤ cutoff) :
    (⟨n, (n + 1).factorization 3, ordinaryFactors (n + 1)⟩ : Candidate) ∈
      candidates K (budget - ∑ q ∈ K, (q + 1).factorization 3) lower cutoff := by
  obtain ⟨ha, hb, hU, hshape⟩ :=
    least_unknown_shape S K n budget hK hn hnK hmin hprime hclosed huniq hsq hcost
  exact candidate_mem_of_shape ha hb hU
    (Finset.prod_pos fun p hp => (mem_ordinaryFactors.mp hp).1.pos) hshape hnK hl hc

end FermatEnum
