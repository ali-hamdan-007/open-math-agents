import ConcreteNode
import StateMass
import Mathlib.Data.Finset.Max

open scoped BigOperators

namespace FermatEnum

/-- The exact support conditions of the finite H2 exclusion. -/
def Admissible (S : Finset ℕ) : Prop :=
  (∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) ∧
  (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ S, p ∣ q+1 → p ∈ S) ∧
  (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ S, ∀ q' ∈ S,
    p ∣ q+1 → p ∣ q'+1 → q = q') ∧
  (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ S, ¬p*p ∣ q+1) ∧
  (∑ q ∈ S, (q+1).factorization 3) ≤ 4

def BoundedH2 : Prop :=
  ∀ S : Finset ℕ, Admissible S → (∀ q ∈ S, q < 2^96) →
    ¬((243/128 : ℚ) - 1/2^79 ≤ stateMass S ∧ stateMass S < 243/128)

private def remainingBudget (K : Finset ℕ) : ℕ :=
  4 - ∑ q ∈ K, padicValNat 3 (q + 1)

private theorem remainingBudget_eq (K : Finset ℕ) :
    remainingBudget K = 4 - ∑ q ∈ K, (q + 1).factorization 3 := by
  simp [remainingBudget, Nat.factorization_def _ Nat.prime_three]

def leastCandidate (K : Finset ℕ) (remaining lower cutoff : ℕ) : Option ℕ :=
  let values := (retainedRows K remaining lower cutoff).image Candidate.value
  if h : values.Nonempty then some (values.min' h) else none

theorem leastCandidate_le_unknown {S K : Finset ℕ} {lower cutoff n q : ℕ}
    (hS : Admissible S) (hK : K ⊆ S)
    (hspan : ∀ p ∈ S, p ∉ K → lower ≤ p)
    (hq : q ∈ S) (hqK : q ∉ K)
    (hpick : leastCandidate K (remainingBudget K) lower cutoff = some n) :
    n ≤ q := by
  obtain ⟨hprime,hclosed,huniq,hsq,hcost⟩ := hS
  rw [remainingBudget_eq] at hpick
  let rows := retainedRows K (4 - ∑ q ∈ K, (q + 1).factorization 3) lower cutoff
  let values := rows.image Candidate.value
  change (if h : values.Nonempty then some (values.min' h) else none) = some n at hpick
  split at hpick
  · rename_i hne
    have hn : n = values.min' hne := (Option.some.inj hpick).symm
    have hmin (p : ℕ) (hp : p ∈ values) : n ≤ p :=
      hn.symm ▸ Finset.min'_le values p hp
    have hnCut : n ≤ cutoff := by
      have hnm : n ∈ values := hn.symm ▸ Finset.min'_mem values hne
      obtain ⟨row, hr, he⟩ := Finset.mem_image.mp hnm
      have hcand := (Finset.mem_filter.mp (show row ∈ rows from hr)).1
      exact he ▸ (mem_candidates_iff.mp hcand).2.2.1
    by_contra! hnq
    let ne : (S \ K).Nonempty := ⟨q, Finset.mem_sdiff.mpr ⟨hq,hqK⟩⟩
    let m := (S \ K).min' ne
    have hm := Finset.mem_sdiff.mp (Finset.min'_mem (S \ K) ne)
    have hmleast (p : ℕ) (hp : p ∈ S) (hpK : p ∉ K) : m ≤ p :=
      Finset.min'_le (S \ K) p (Finset.mem_sdiff.mpr ⟨hp,hpK⟩)
    have hmknown (p : ℕ) (hp : p ∈ S) (hpm : p < m) : p ∈ K := by
      by_contra hpk
      exact (not_le_of_gt hpm) (hmleast p hp hpk)
    have hmcut : m ≤ cutoff := (hmleast q hq hqK).trans (hnq.le.trans hnCut)
    have hcand := least_unknown_mem_candidates hK hm.1 hm.2 hmknown
      hprime hclosed huniq hsq hcost (hspan m hm.1 hm.2) hmcut
    have hret : (⟨m,(m+1).factorization 3,ordinaryFactors (m+1)⟩ : Candidate) ∈
        retainedRows K (4 - ∑ q ∈ K, (q+1).factorization 3) lower cutoff :=
      Finset.mem_filter.mpr ⟨hcand, primeFilter_of_prime (hprime m hm.1).1⟩
    have hmem : m ∈ values := Finset.mem_image.mpr ⟨_, hret, rfl⟩
    exact (not_le_of_gt (lt_of_le_of_lt (hmleast q hq hqK) hnq)) (hmin m hmem)
  · simp at hpick

def checkedLeaf (K : Finset ℕ) (remaining lower cutoff : ℕ) : Bool :=
  decide (stateNum K * 2 ^ 79 * 2 ^ 150 <
    stateDen K * (243 * 2 ^ 72 - 1) * (2 ^ 150 - nodeUnits K remaining lower cutoff))

/-- Arithmetic cutoff from the bounded replay. The cutoff is a search
optimization, so its specific formula is irrelevant to soundness. -/
def defaultCutoff (K : Finset ℕ) (_lower : ℕ) : ℕ :=
  let num := stateNum K
  let den := stateDen K
  let narrow := (243 * 2 ^ 72 - 1) * den - 2 ^ 79 * num
  min (2 ^ 96 - 1) (max 300
    (12 * ((holes K).card + remainingBudget K + 5) * 2 ^ 79 * num / narrow))

/-- Deterministic depth-fuel search. A successful leaf certifies an exact cap.
An inconclusive leaf or exhausted fuel returns false. -/
def run (cutFor : Finset ℕ → ℕ → ℕ) : ℕ → Finset ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, K, lower =>
    let next := adaptiveLower lower (stateNum K) (stateDen K)
    let cutoff := cutFor K next
    let remaining := remainingBudget K
    if checkedLeaf K remaining next cutoff then true
    else
      match leastCandidate K remaining next cutoff with
      | none => false
      | some n => run cutFor fuel (insert n K) (n + 1) && run cutFor fuel K (n + 1)

theorem run_sound (cutFor : Finset ℕ → ℕ → ℕ) (fuel : ℕ) :
    ∀ K lower, run cutFor fuel K lower = true →
    ∀ S, Admissible S → (∀ q ∈ S, q < 2^96) →
      (243/128 : ℚ) - 1/2^79 ≤ stateMass S → stateMass S < 243/128 →
      K ⊆ S → (∀ q ∈ S, q ∉ K → lower ≤ q) → False := by
  induction fuel with
  | zero =>
    intro K lower h
    simp [run] at h
  | succ fuel ih =>
    intro K lower hrun S hS hbounded hlow hhigh hK hspan
    let next := adaptiveLower lower (stateNum K) (stateDen K)
    let cutoff := cutFor K next
    let remaining := remainingBudget K
    change (if checkedLeaf K remaining next cutoff then true else
      match leastCandidate K remaining next cutoff with
      | none => false
      | some n => run cutFor fuel (insert n K) (n+1) && run cutFor fuel K (n+1)) =
      true at hrun
    have hprime := hS.1
    have hpos : ∀ q ∈ S, 0 < q := fun q hq => (hprime q hq).1.pos
    have hposK : ∀ q ∈ K, 0 < q := fun q hq => hpos q (hK hq)
    have hnext (q : ℕ) (hq : q ∈ S) (hqK : q ∉ K) : next ≤ q :=
      adaptiveLower_le_unknown hK hpos hhigh hq hqK (hspan q hq hqK)
    by_cases hleaf : checkedLeaf K remaining next cutoff = true
    · obtain ⟨_,hclosed,huniq,hsq,hcost⟩ := hS
      have hint := of_decide_eq_true hleaf
      rw [show remaining = _ from remainingBudget_eq K] at hint
      have hpruned := concrete_node_prune S K next cutoff 4 (stateNum K) (stateDen K)
        hK hprime hclosed huniq hsq hcost
        (fun q hq => let h := Finset.mem_sdiff.mp hq; ⟨hnext q h.1 h.2, hbounded q h.1⟩)
        (stateDen_pos hposK) (stateMass_eq_num_div hposK).symm hint
      exact (not_lt_of_ge hlow) hpruned
    · simp [hleaf] at hrun
      cases hpick : leastCandidate K remaining next cutoff with
      | none => simp [hpick] at hrun
      | some n =>
        simp only [hpick, Bool.and_eq_true] at hrun
        have hskip (q : ℕ) (hq : q ∈ S) (hqK : q ∉ K) : n ≤ q :=
          leastCandidate_le_unknown hS hK hnext hq hqK hpick
        by_cases hn : n ∈ S
        · have hKi : insert n K ⊆ S := Finset.insert_subset_iff.mpr ⟨hn,hK⟩
          apply ih (insert n K) (n+1) hrun.1 S hS hbounded hlow hhigh hKi
          intro q hq hqKi
          have hqK : q ∉ K := fun hk => hqKi (Finset.mem_insert_of_mem hk)
          have hne : n ≠ q := fun he => hqKi (Finset.mem_insert.mpr (Or.inl he.symm))
          exact Nat.succ_le_of_lt (lt_of_le_of_ne (hskip q hq hqK) hne)
        · apply ih K (n+1) hrun.2 S hS hbounded hlow hhigh hK
          intro q hq hqK
          have hne : n ≠ q := fun he => hn (he.symm ▸ hq)
          exact Nat.succ_le_of_lt (lt_of_le_of_ne (hskip q hq hqK) hne)

theorem boundedH2_of_run (cutFor : Finset ℕ → ℕ → ℕ) (fuel : ℕ)
    (h : run cutFor fuel ∅ 5 = true) : BoundedH2 := by
  intro S hS hbounded hwindow
  apply run_sound cutFor fuel ∅ 5 h S hS hbounded hwindow.1 hwindow.2 (Finset.empty_subset S)
  intro q hq _
  obtain ⟨qp,hq2,hq3⟩ := hS.1 q hq
  have hqodd := qp.eq_two_or_odd.resolve_left hq2
  have hq2le := qp.two_le
  omega

end FermatEnum
