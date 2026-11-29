import Replay

open scoped BigOperators

namespace FermatEnum

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem no_seven_subset_replay : run defaultCutoff 3 ∅ 8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem no_five_replay : run defaultCutoff 6 ∅ 6 = true := by
  decide +kernel

/-- Every admissible support in the widened width-79 target window contains 5. -/
theorem five_mem_of_width79 (S : Finset ℕ) (hS : Admissible S)
    (hbounded : ∀ q ∈ S, q < 2 ^ 96)
    (hlow : (243 / 128 : ℚ) - 1 / 2 ^ 79 ≤ stateMass S)
    (hhigh : stateMass S < 243 / 128) :
    5 ∈ S := by
  by_contra hfive
  apply run_sound defaultCutoff 6 ∅ 6 no_five_replay S hS hbounded hlow hhigh
    (Finset.empty_subset S)
  intro q hq _
  obtain ⟨qp, hq2, hq3⟩ := hS.1 q hq
  have hq5 : q ≠ 5 := fun h => hfive (h ▸ hq)
  have hqodd := qp.eq_two_or_odd.resolve_left hq2
  have hq2le := qp.two_le
  omega

end FermatEnum

#print axioms FermatEnum.no_seven_subset_replay
#print axioms FermatEnum.no_five_replay
#print axioms FermatEnum.five_mem_of_width79
