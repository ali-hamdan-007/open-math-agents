import Replay

namespace FermatEnum

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 200000 in
theorem fiveWithoutSevenReplay : run defaultCutoff 5 {5} 8 = true := by
  decide +kernel

theorem seven_mem_of_five_mem_of_window (S : Finset ℕ) (hS : Admissible S)
    (hbounded : ∀ q ∈ S, q < 2^96)
    (hlow : 243/128 - 1/2^79 ≤ stateMass S) (hhigh : stateMass S < 243/128)
    (hfive : 5 ∈ S) : 7 ∈ S := by
  by_contra hseven
  apply run_sound defaultCutoff 5 {5} 8 fiveWithoutSevenReplay S hS hbounded hlow hhigh
  · exact Finset.singleton_subset_iff.mpr hfive
  · intro q hq hq5
    obtain ⟨hp,h2,h3⟩ := hS.1 q hq
    have hodd := hp.eq_two_or_odd.resolve_left h2
    have htwo := hp.two_le
    have h5 : q ≠ 5 := by simpa using hq5
    have h7 : q ≠ 7 := fun h => hseven (h ▸ hq)
    omega

end FermatEnum

#print axioms FermatEnum.seven_mem_of_five_mem_of_window
