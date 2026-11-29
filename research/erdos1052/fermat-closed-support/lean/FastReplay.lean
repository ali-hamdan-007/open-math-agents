import Replay
import FastPure
import TernaryCost

open scoped BigOperators

namespace FermatEnum

abbrev RowGenerator := Finset ℕ → ℕ → ℕ → ℕ → Finset Candidate

def fastNodeUnits (K : Finset ℕ) (rows : Finset Candidate) (remaining lower cutoff : ℕ) : ℕ :=
  let fallback := aboveCutoff (2^150) lower cutoff (2^96)
  (∑ p ∈ holes K, holeCap rows (2^150) fallback p) +
    remaining * paidCap rows (2^150) fallback + fastPureUnits lower

theorem fastNodeUnits_eq (K : Finset ℕ) (remaining lower cutoff : ℕ) :
    fastNodeUnits K (retainedRows K remaining lower cutoff) remaining lower cutoff =
      nodeUnits K remaining lower cutoff := by
  simp only [fastNodeUnits, nodeUnits, fastPureUnits_eq]

def leastFromRows (rows : Finset Candidate) : Option ℕ :=
  let values := rows.image Candidate.value
  if h : values.Nonempty then some (values.min' h) else none

theorem leastFromRows_retained (K : Finset ℕ) (remaining lower cutoff : ℕ) :
    leastFromRows (retainedRows K remaining lower cutoff) =
      leastCandidate K remaining lower cutoff := rfl

def cutoffFromState (K : Finset ℕ) (remaining num den : ℕ) : ℕ :=
  let narrow := (243*2^72-1)*den-2^79*num
  min (2^96-1) (max 300 (12*((holes K).card+remaining+5)*2^79*num/narrow))

private theorem fastBudget_eq (K : Finset ℕ) :
    remainingBudget K = 4 - ∑ q ∈ K, padicValNat 3 (q+1) :=
  remainingBudget_eq K

theorem cutoffFromState_eq (K : Finset ℕ) (lower : ℕ) :
    cutoffFromState K (remainingBudget K) (stateNum K) (stateDen K) = defaultCutoff K lower := by
  rw [fastBudget_eq]
  rfl

/-- Each node computes its state products, ternary budget, and candidate rows once.
The same row set feeds the leaf test and the least-candidate branch. -/
def fastRun (generate : RowGenerator) : ℕ → Finset ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel+1, K, lower =>
    let num := stateNum K
    let den := stateDen K
    let remaining := remainingBudget K
    let next := adaptiveLower lower num den
    let cutoff := cutoffFromState K remaining num den
    let rows := generate K remaining next cutoff
    if num*2^79*2^150 < den*(243*2^72-1)*(2^150-fastNodeUnits K rows remaining next cutoff) then true
    else match leastFromRows rows with
      | none => false
      | some n => fastRun generate fuel (insert n K) (n+1) && fastRun generate fuel K (n+1)

/-- Any extensionally equivalent row generator can use the same kernel soundness proof. -/
theorem fastRun_eq (generate : RowGenerator)
    (hgen : ∀ K b l c, generate K b l c = retainedRows K b l c) :
    ∀ fuel K lower, fastRun generate fuel K lower = run defaultCutoff fuel K lower := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ f ih =>
    intro K lower
    let next := adaptiveLower lower (stateNum K) (stateDen K)
    let c := defaultCutoff K next
    let b := remainingBudget K
    have hcut : cutoffFromState K b (stateNum K) (stateDen K) = c := cutoffFromState_eq K next
    rw [fastRun]
    try dsimp only
    rw [hcut, hgen, fastNodeUnits_eq, leastFromRows_retained]
    rw [fastBudget_eq, run]
    try dsimp only
    unfold checkedLeaf
    simp only [decide_eq_true_eq, ih]
    rfl

theorem boundedH2_of_fastRun (generate : RowGenerator)
    (hgen : ∀ K b l c, generate K b l c = retainedRows K b l c)
    (fuel : ℕ) (h : fastRun generate fuel ∅ 5 = true) : BoundedH2 :=
  boundedH2_of_run defaultCutoff fuel ((fastRun_eq generate hgen fuel ∅ 5) ▸ h)

end FermatEnum

#print axioms FermatEnum.boundedH2_of_fastRun
