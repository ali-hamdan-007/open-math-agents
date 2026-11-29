import Candidates
import Groups
import PrimeFilter
import Mathlib.Algebra.Order.Floor.Div

open scoped BigOperators

namespace FermatEnum

def lossUnits (scale n : ℕ) : ℕ := (2*scale + n)/(n+1)

theorem lossUnits_eq_ceil (scale n : ℕ) :
    lossUnits scale n = (2*scale) ⌈/⌉ (n+1) := by
  simp [lossUnits, Nat.ceilDiv_eq_add_pred_div, ← Nat.add_assoc]

theorem lossUnits_antitone (scale : ℕ) : Antitone (lossUnits scale) := by
  intro p q hpq
  rw [lossUnits_eq_ceil, lossUnits_eq_ceil, ceilDiv_le_iff_le_mul (Nat.succ_pos q)]
  exact ((ceilDiv_le_iff_le_mul (Nat.succ_pos p)).mp le_rfl).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right hpq 1))

def aboveCutoff (scale lower cutoff limit : ℕ) : ℕ :=
  let h := max lower (cutoff+1)
  if h < limit then lossUnits scale h else 0

def assignedHole (U : Finset ℕ) : ℕ :=
  if h : U.Nonempty then U.min' h else 0

def retainedRows (K : Finset ℕ) (remaining lower cutoff : ℕ) : Finset Candidate :=
  (candidates K remaining lower cutoff).filter (fun row => primeFilter row.value)

def holeCap (rows : Finset Candidate) (scale fallback hole : ℕ) : ℕ :=
  max fallback ((rows.filter (fun r => r.children.Nonempty ∧ assignedHole r.children = hole)).sup
    (fun r => lossUnits scale r.value))

def paidCap (rows : Finset Candidate) (scale fallback : ℕ) : ℕ :=
  max fallback ((rows.filter (fun r => r.children = ∅ ∧ 0 < r.cost)).sup
    (fun r => lossUnits scale r.value))

theorem lossUnits_le_aboveCutoff {scale lower cutoff limit n : ℕ}
    (hl : lower ≤ n) (hc : cutoff < n) (hn : n < limit) :
    lossUnits scale n ≤ aboveCutoff scale lower cutoff limit := by
  have he : max lower (cutoff+1) ≤ n := max_le hl hc
  simpa [aboveCutoff, he.trans_lt hn] using lossUnits_antitone scale he

theorem lossUnits_le_holeCap {scale lower cutoff limit n : ℕ} {rows : Finset Candidate}
    (hrow : n ≤ cutoff → (⟨n,(n+1).factorization 3,ordinaryFactors (n+1)⟩ : Candidate) ∈ rows)
    (hU : (ordinaryFactors (n+1)).Nonempty) (hl : lower ≤ n) (hn : n < limit) :
    lossUnits scale n ≤ holeCap rows scale (aboveCutoff scale lower cutoff limit) (leastBottomHole n) := by
  by_cases hc : n ≤ cutoff
  · apply le_trans _ (le_max_right _ _)
    exact Finset.le_sup (f := fun r : Candidate => lossUnits scale r.value)
      (Finset.mem_filter.mpr ⟨hrow hc,hU,rfl⟩)
  · exact (lossUnits_le_aboveCutoff hl (by omega) hn).trans (le_max_left _ _)

theorem lossUnits_le_paidCap {scale lower cutoff limit n : ℕ} {rows : Finset Candidate}
    (hrow : n ≤ cutoff → (⟨n,(n+1).factorization 3,ordinaryFactors (n+1)⟩ : Candidate) ∈ rows)
    (hU : ordinaryFactors (n+1) = ∅) (hcost : 0 < (n+1).factorization 3)
    (hl : lower ≤ n) (hn : n < limit) :
    lossUnits scale n ≤ paidCap rows scale (aboveCutoff scale lower cutoff limit) := by
  by_cases hc : n ≤ cutoff
  · apply le_trans _ (le_max_right _ _)
    exact Finset.le_sup (f := fun r : Candidate => lossUnits scale r.value)
      (Finset.mem_filter.mpr ⟨hrow hc,hU,hcost⟩)
  · exact (lossUnits_le_aboveCutoff hl (by omega) hn).trans (le_max_left _ _)

/-- Coverage for the actual remaining budget and the fixed prime filter. -/
theorem actual_bottom_cap_coverage (S K B : Finset ℕ) (budget lower cutoff limit scale : ℕ)
    (hK : K ⊆ S) (hB : B ⊆ S \ K)
    (hchildren : ∀ n ∈ B, ordinaryFactors (n+1) ⊆ K)
    (hprime : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (huniq : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ S, ∀ q' ∈ S,
      p ∣ q+1 → p ∣ q'+1 → q=q')
    (hsq : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ S, ¬p*p ∣ q+1)
    (hcost : (∑ q ∈ S, (q+1).factorization 3) ≤ budget)
    (hspan : ∀ n ∈ B, lower ≤ n ∧ n < limit) :
    let rows := retainedRows K (budget - ∑ q ∈ K, (q+1).factorization 3) lower cutoff
    let fallback := aboveCutoff scale lower cutoff limit
    (∀ n ∈ holeBottoms B, lossUnits scale n ≤ holeCap rows scale fallback (leastBottomHole n)) ∧
    (∀ n ∈ paidBottoms B, lossUnits scale n ≤ paidCap rows scale fallback) := by
  intro rows fallback
  have covered (n : ℕ) (hn : n ∈ B) (hc : n ≤ cutoff) :
      (⟨n,(n+1).factorization 3,ordinaryFactors (n+1)⟩ : Candidate) ∈ rows := by
    obtain ⟨hs,hk⟩ := Finset.mem_sdiff.mp (hB hn)
    exact Finset.mem_filter.mpr ⟨unknown_mem_candidates hK hs hk (hchildren n hn)
      hprime huniq hsq hcost (hspan n hn).1 hc, primeFilter_of_prime (hprime n hs).1⟩
  constructor
  · intro n hn
    obtain ⟨hb,hU⟩ := Finset.mem_filter.mp hn
    exact lossUnits_le_holeCap (covered n hb) hU (hspan n hb).1 (hspan n hb).2
  · intro n hn
    obtain ⟨hb,hU,hbpos⟩ := Finset.mem_filter.mp hn
    exact lossUnits_le_paidCap (covered n hb) hU hbpos (hspan n hb).1 (hspan n hb).2

end FermatEnum

#print axioms FermatEnum.actual_bottom_cap_coverage
