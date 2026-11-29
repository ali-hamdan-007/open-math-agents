import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.NormNum

/-! Finite rational arithmetic for the exponent-eleven branch without 11. -/

namespace Erdos1052E11.FiniteWeights

open scoped BigOperators

def displayed : Finset ℕ := {5, 23, 47, 191, 383, 71, 53, 107, 431, 647}

def cost (q : ℕ) : ℕ :=
  if q = 71 then 2
  else if q = 53 ∨ q = 107 ∨ q = 431 then 3
  else if q = 647 then 4
  else 1

theorem cost_eq_factorization : ∀ q ∈ displayed, cost q = (q + 1).factorization 3 := by
  decide +kernel

def weight (q : ℕ) : ℚ :=
  if q = 5 then (6 / 5) * (20 / 19) * (38 / 37) * (74 / 73) * (1460 / 1458)
  else if q = 23 then (24 / 23) * (138 / 137) * (548 / 546)
  else if q = 47 then (48 / 47) * (282 / 281) * (1124 / 1122)
  else if q = 191 then (192 / 191) * (4584 / 4582)
  else if q = 383 then (384 / 383) * (1532 / 1530)
  else if q = 71 then (72 / 71) * (284 / 282)
  else if q = 53 then (54 / 53) * (212 / 211) * (422 / 420)
  else if q = 107 then (108 / 107) * (642 / 640)
  else if q = 431 then (432 / 431) * (1724 / 1722)
  else if q = 647 then (648 / 647) * (3882 / 3880)
  else 1

def coreAndMersenne : ℚ :=
  (1 + 1 / 2 ^ 20) * (16384 / 10935) * (5 / 6) * (32 / 31) * (62 / 61) *
    (488 / 486) * (128 / 127) * (762 / 760) * (2048 / 2047)

def positiveTail : ℚ :=
  (1536 / 1534) * (1152 / 1150) * (2304 / 2302) * (864 / 862) * (3456 / 3454) *
    (2592 / 2590) * (5184 / 5182) * (972 / 970) * (7776 / 7774) * (729 / 726)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
private theorem force_displayed_check :
    ∀ M ∈ displayed.powerset, 5 ∈ M → (∑ q ∈ M, cost q) ≤ 8 →
      2 ≤ coreAndMersenne * positiveTail * ∏ q ∈ M, weight q →
      47 ∈ M ∧ 53 ∈ M ∧ 71 ∈ M := by
  decide +kernel

/-- In a feasible displayed set, omitting any of 47, 53, or 71 leaves weight below two. -/
theorem force_displayed {M : Finset ℕ} (hM : M ⊆ displayed)
    (h5 : 5 ∈ M) (hcost : (∑ q ∈ M, cost q) ≤ 8)
    (hweight : 2 ≤ coreAndMersenne * positiveTail * ∏ q ∈ M, weight q) :
    47 ∈ M ∧ 53 ∈ M ∧ 71 ∈ M :=
  force_displayed_check M (Finset.mem_powerset.mpr hM) h5 hcost hweight

/-- After the positive-three tail is removed, the paid factors have weight below two. -/
theorem final_weight_lt_two :
    coreAndMersenne * ∏ q ∈ ({5, 23, 47, 53, 71} : Finset ℕ), weight q < 2 := by
  norm_num [coreAndMersenne, weight]

end Erdos1052E11.FiniteWeights

#print axioms Erdos1052E11.FiniteWeights.force_displayed
#print axioms Erdos1052E11.FiniteWeights.final_weight_lt_two
#print axioms Erdos1052E11.FiniteWeights.cost_eq_factorization
