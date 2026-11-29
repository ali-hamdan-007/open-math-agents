import Replay

open scoped BigOperators

namespace FermatEnum

/-- The admissible bounded supports extending the current prefix K, with
every unknown prime at least lower, miss the target window. -/
def CylinderClosed (K : Finset ℕ) (lower : ℕ) : Prop :=
  ∀ S, Admissible S → (∀ q ∈ S, q < 2 ^ 96) →
    (243 / 128 : ℚ) - 1 / 2 ^ 79 ≤ stateMass S → stateMass S < 243 / 128 →
    K ⊆ S → (∀ q ∈ S, q ∉ K → lower ≤ q) → False

/-- The same one-step candidate used by the deterministic checker. -/
def cylinderPick (cutFor : Finset ℕ → ℕ → ℕ) (K : Finset ℕ) (lower : ℕ) : Option ℕ :=
  let next := adaptiveLower lower (stateNum K) (stateDen K)
  leastCandidate K (4 - ∑ q ∈ K, padicValNat 3 (q + 1)) next (cutFor K next)

theorem cylinder_closed_of_run (cutFor : Finset ℕ → ℕ → ℕ) (fuel : ℕ)
    (K : Finset ℕ) (lower : ℕ) (h : run cutFor fuel K lower = true) :
    CylinderClosed K lower :=
  run_sound cutFor fuel K lower h

/-- Composes two prefix exclusions. Their proofs can be imported separately
and may use different fuel or any other sound certificate. -/
theorem cylinder_closed_of_pick (cutFor : Finset ℕ → ℕ → ℕ) (K : Finset ℕ)
    (lower n : ℕ) (hpick : cylinderPick cutFor K lower = some n)
    (hinclude : CylinderClosed (insert n K) (n + 1))
    (hexclude : CylinderClosed K (n + 1)) :
    CylinderClosed K lower := by
  intro S hS hbounded hlow hhigh hK hspan
  have hpos : ∀ q ∈ S, 0 < q := fun q hq => (hS.1 q hq).1.pos
  let next := adaptiveLower lower (stateNum K) (stateDen K)
  have hnext (q : ℕ) (hq : q ∈ S) (hqK : q ∉ K) : next ≤ q :=
    adaptiveLower_le_unknown hK hpos hhigh hq hqK (hspan q hq hqK)
  have hskip (q : ℕ) (hq : q ∈ S) (hqK : q ∉ K) : n ≤ q :=
    leastCandidate_le_unknown hS hK hnext hq hqK hpick
  by_cases hn : n ∈ S
  · have hKi : insert n K ⊆ S := Finset.insert_subset_iff.mpr ⟨hn,hK⟩
    apply hinclude S hS hbounded hlow hhigh hKi
    intro q hq hqKi
    have hqK : q ∉ K := fun hk => hqKi (Finset.mem_insert_of_mem hk)
    have hne : n ≠ q := fun he => hqKi (Finset.mem_insert.mpr (Or.inl he.symm))
    exact Nat.succ_le_of_lt (lt_of_le_of_ne (hskip q hq hqK) hne)
  · apply hexclude S hS hbounded hlow hhigh hK
    intro q hq hqK
    have hne : n ≠ q := fun he => hn (he.symm ▸ hq)
    exact Nat.succ_le_of_lt (lt_of_le_of_ne (hskip q hq hqK) hne)

/-- Same-fuel reassembly for callers that need a Boolean replay theorem.
The child theorem proofs are used as equalities only. -/
theorem run_succ_of_chunks (cutFor : Finset ℕ → ℕ → ℕ) (fuel : ℕ)
    (K : Finset ℕ) (lower n : ℕ) (hpick : cylinderPick cutFor K lower = some n)
    (hinclude : run cutFor fuel (insert n K) (n + 1) = true)
    (hexclude : run cutFor fuel K (n + 1) = true) :
    run cutFor (fuel + 1) K lower = true := by
  rw [run]
  split
  · rfl
  · change (match cylinderPick cutFor K lower with
      | none => false
      | some j => run cutFor fuel (insert j K) (j + 1) && run cutFor fuel K (j + 1)) = true
    rw [hpick]
    change (run cutFor fuel (insert n K) (n + 1) && run cutFor fuel K (n + 1)) = true
    rw [hinclude, hexclude]
    rfl

end FermatEnum

#print axioms FermatEnum.cylinder_closed_of_pick
#print axioms FermatEnum.run_succ_of_chunks
