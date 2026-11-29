import FiveWithoutSeven
import NoFive

namespace FermatEnum

theorem five_seven_mem_of_window (S : Finset ℕ) (hS : Admissible S)
    (hbounded : ∀ q ∈ S, q < 2^96)
    (hlow : (243/128 : ℚ) - 1/2^79 ≤ stateMass S) (hhigh : stateMass S < 243/128) :
    5 ∈ S ∧ 7 ∈ S := by
  have hfive := five_mem_of_width79 S hS hbounded hlow hhigh
  exact ⟨hfive, seven_mem_of_five_mem_of_window S hS hbounded hlow hhigh hfive⟩

end FermatEnum

#print axioms FermatEnum.five_seven_mem_of_window
