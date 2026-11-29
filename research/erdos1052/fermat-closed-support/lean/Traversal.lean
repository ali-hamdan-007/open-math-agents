import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.NormNum

namespace FermatEnumeration

/-- A support is consistent with the known primes and the lower candidate cutoff. -/
def Consistent (S K : Finset ℕ) (lower : ℕ) : Prop :=
  K ⊆ S ∧ ∀ q ∈ S, q ∉ K → lower ≤ q

/-- Leaves record an exact rational cap or a separate proof of impossibility. -/
inductive Tree where
  | cap (upperNumerator upperDenominator : ℕ)
  | dead
  | branch (n : ℕ) (withCandidate withoutCandidate : Tree)

/-- The verifier checks the candidate, validates each cap, and compares fractions over ℕ. -/
def verify (pick : Finset ℕ → ℕ → Option ℕ)
    (checkCap : Finset ℕ → ℕ → ℕ → ℕ → Bool)
    (checkDead : Finset ℕ → ℕ → Bool) (lowNum lowDen : ℕ) :
    Tree → Finset ℕ → ℕ → Bool
  | .cap num den, K, lower =>
      checkCap K lower num den && decide (0 < den ∧ num * lowDen < lowNum * den)
  | .dead, K, lower => checkDead K lower
  | .branch n yes no, K, lower =>
      (pick K lower == some n) &&
      verify pick checkCap checkDead lowNum lowDen yes (insert n K) (n + 1) &&
      verify pick checkCap checkDead lowNum lowDen no K (n + 1)

theorem Consistent.include_branch {S K : Finset ℕ} {lower n : ℕ}
    (h : Consistent S K lower) (hn : n ∈ S)
    (hskip : ∀ q ∈ S, q ∉ K → n ≤ q) :
    Consistent S (insert n K) (n + 1) := by
  refine ⟨?_, ?_⟩
  · intro q hq
    obtain rfl | hq := Finset.mem_insert.mp hq
    · exact hn
    · exact h.1 hq
  · intro q hq hqnot
    exact Nat.succ_le_of_lt (lt_of_le_of_ne
      (hskip q hq (fun hqK => hqnot (Finset.mem_insert_of_mem hqK)))
      (fun hEq => hqnot (Finset.mem_insert.mpr (Or.inl hEq.symm))))

theorem Consistent.exclude_branch {S K : Finset ℕ} {lower n : ℕ}
    (h : Consistent S K lower) (hn : n ∉ S)
    (hskip : ∀ q ∈ S, q ∉ K → n ≤ q) :
    Consistent S K (n + 1) := by
  refine ⟨h.1, fun q hq hqnot => ?_⟩
  exact Nat.succ_le_of_lt (lt_of_le_of_ne (hskip q hq hqnot)
    (fun hEq => hn (by rwa [hEq])))

/-- Candidate rows can arrive in any order. -/
def chooseLeast (rows : Finset ℕ → ℕ → List ℕ) (K : Finset ℕ) (lower : ℕ) :
    Option ℕ :=
  (rows K lower).min?

/-- The least unknown prime suffices for candidate completeness inside the cutoff. -/
theorem chooseLeast_skip (rows : Finset ℕ → ℕ → List ℕ)
    (cutoff : Finset ℕ → ℕ → ℕ) (model : Finset ℕ → Prop)
    (bounded : ∀ K lower q, q ∈ rows K lower → q ≤ cutoff K lower)
    (complete : ∀ K lower S, model S → Consistent S K lower →
      ∀ q ∈ S, q ∉ K → (∀ x ∈ S, x ∉ K → q ≤ x) →
      q ≤ cutoff K lower → q ∈ rows K lower) :
    ∀ K lower n, chooseLeast rows K lower = some n →
      ∀ S, model S → Consistent S K lower → ∀ q ∈ S, q ∉ K → n ≤ q := by
  intro K lower n hPick S hS hCons q hq hqK
  obtain ⟨hn, hmin⟩ := List.min?_eq_some_iff.mp hPick
  by_contra! h
  have hUnknown : (S \ K).Nonempty := ⟨q, Finset.mem_sdiff.mpr ⟨hq, hqK⟩⟩
  let m := (S \ K).min' hUnknown
  have hm := Finset.mem_sdiff.mp (Finset.min'_mem (S \ K) hUnknown)
  have hLeast (x : ℕ) (hx : x ∈ S) (hxK : x ∉ K) : m ≤ x :=
    Finset.min'_le (S \ K) x (Finset.mem_sdiff.mpr ⟨hx, hxK⟩)
  have hmCut : m ≤ cutoff K lower := (hLeast q hq hqK).trans
    (h.le.trans (bounded K lower n hn))
  exact (not_le_of_gt (lt_of_le_of_lt (hLeast q hq hqK) h))
    (hmin m (complete K lower S hS hCons m hm.1 hm.2 hLeast hmCut))

/-- An accepted tree excludes all consistent models of the target interval.
The branch condition requires no unknown prime below the selected candidate.
The leaf conditions certify the chosen cap or directly rule out the state. -/
theorem verify_sound
    (pick : Finset ℕ → ℕ → Option ℕ)
    (checkCap : Finset ℕ → ℕ → ℕ → ℕ → Bool)
    (checkDead : Finset ℕ → ℕ → Bool)
    (admissible : Finset ℕ → Prop) (mass : Finset ℕ → ℚ)
    (lowNum lowDen : ℕ) (hDen : 0 < lowDen) (upper : ℚ)
    (skip : ∀ K lower n, pick K lower = some n →
      ∀ S, admissible S → (lowNum : ℚ) / lowDen ≤ mass S → mass S < upper →
        Consistent S K lower → ∀ q ∈ S, q ∉ K → n ≤ q)
    (capSound : ∀ K lower num den, checkCap K lower num den = true →
      ∀ S, admissible S → (lowNum : ℚ) / lowDen ≤ mass S → mass S < upper →
        Consistent S K lower → mass S ≤ (num : ℚ) / den)
    (deadSound : ∀ K lower, checkDead K lower = true →
      ∀ S, admissible S → (lowNum : ℚ) / lowDen ≤ mass S → mass S < upper →
        Consistent S K lower → False)
    (tr : Tree) :
    ∀ K lower, verify pick checkCap checkDead lowNum lowDen tr K lower = true →
      ∀ S, admissible S → (lowNum : ℚ) / lowDen ≤ mass S → mass S < upper →
        Consistent S K lower → False := by
  induction tr with
  | cap num den =>
      intro K lower h S hS hLow hHigh hCons
      have hc : checkCap K lower num den = true ∧
          decide (0 < den ∧ num * lowDen < lowNum * den) = true := by
        simpa only [verify, Bool.and_eq_true] using h
      obtain ⟨hDenCap, hInteger⟩ := of_decide_eq_true hc.2
      have hCast : (num : ℚ) * (lowDen : ℚ) < (lowNum : ℚ) * (den : ℚ) := by
        exact_mod_cast hInteger
      have hLess : (num : ℚ) / den < (lowNum : ℚ) / lowDen :=
        (div_lt_div_iff₀ (by exact_mod_cast hDenCap) (by exact_mod_cast hDen)).2 hCast
      exact (not_lt_of_ge hLow) ((capSound K lower num den hc.1 S hS hLow hHigh hCons).trans_lt hLess)
  | dead =>
      exact deadSound
  | branch n yes no ihYes ihNo =>
      intro K lower h S hS hLow hHigh hCons
      simp only [verify, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hPick, hYes⟩, hNo⟩ := h
      have hSkip := skip K lower n hPick S hS hLow hHigh hCons
      by_cases hn : n ∈ S
      · exact ihYes (insert n K) (n + 1) hYes S hS hLow hHigh (hCons.include_branch hn hSkip)
      · exact ihNo K (n + 1) hNo S hS hLow hHigh (hCons.exclude_branch hn hSkip)

/-- Instantiate the certificate at the empty support after proving the three local soundness rules. -/
theorem no_support_of_empty {model : Finset ℕ → Prop} {lower : ℕ}
    (minSupport : ∀ S, model S → ∀ q ∈ S, lower ≤ q)
    (exclude : ∀ S, model S → Consistent S ∅ lower → False) :
    ∀ S, ¬model S := by
  intro S hS
  exact exclude S hS ⟨Finset.empty_subset _, fun q hq _ => minSupport S hS q hq⟩

/-- Convert the verified empty-root exclusion at cutoff five to the exact window of H2. -/
theorem width79_from_empty (admissible : Finset ℕ → Prop) (mass : Finset ℕ → ℚ)
    (minSupport : ∀ S, admissible S → ∀ q ∈ S, 5 ≤ q)
    (exclude : ∀ S, admissible S →
      ((243 * 2^72 - 1 : ℕ) : ℚ) / ((2^79 : ℕ) : ℚ) ≤ mass S →
      mass S < 243/128 → Consistent S ∅ 5 → False) :
    ∀ S, admissible S → ¬((243/128 : ℚ) - 1/2^79 ≤ mass S ∧ mass S < 243/128) := by
  intro S hS hWindow
  have hEdge : ((243 * 2^72 - 1 : ℕ) : ℚ) / ((2^79 : ℕ) : ℚ) =
      (243/128 : ℚ) - 1/2^79 := by norm_num
  exact exclude S hS (hEdge.symm ▸ hWindow.1) hWindow.2
    ⟨Finset.empty_subset _, fun q hq _ => minSupport S hS q hq⟩

end FermatEnumeration
