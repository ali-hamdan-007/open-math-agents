import ConcreteNode

open scoped BigOperators

namespace FermatEnum

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem empty_node_18_certificate :
    1 * 2 ^ 79 * 2 ^ 150 < (1 : ℕ) * (243 * 2 ^ 72 - 1) *
      (2 ^ 150 - nodeUnits ∅ 4 18 300) := by
  decide +kernel

/-- An admissible support in the widened target window contains a prime below 18. -/
theorem exists_prime_below_18 (S : Finset ℕ)
    (hprime : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (hclosed : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ S, p ∣ q + 1 → p ∈ S)
    (huniq : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ S, ∀ q' ∈ S,
      p ∣ q + 1 → p ∣ q' + 1 → q = q')
    (hsq : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ S, ¬p * p ∣ q + 1)
    (hcost : (∑ q ∈ S, (q + 1).factorization 3) ≤ 4)
    (hceiling : ∀ q ∈ S, q < 2 ^ 96)
    (hwin : (243 / 128 : ℚ) - 1 / 2 ^ 79 ≤ ∏ q ∈ S, (1 + 1 / (q : ℚ))) :
    ∃ q ∈ S, q.Prime ∧ q < 18 := by
  by_contra! h
  have hspan : ∀ q ∈ S \ (∅ : Finset ℕ), 18 ≤ q ∧ q < 2 ^ 96 := by
    intro q hq
    have hq' := (Finset.mem_sdiff.mp hq).1
    exact ⟨h q hq' (hprime q hq').1, hceiling q hq'⟩
  have hprune := concrete_node_prune S ∅ 18 300 4 1 1
    (Finset.empty_subset S) hprime hclosed huniq hsq hcost hspan (by decide)
    (by simp) (by simpa using empty_node_18_certificate)
  exact (not_lt_of_ge hwin) hprune

end FermatEnum

#print axioms FermatEnum.empty_node_18_certificate
#print axioms FermatEnum.exists_prime_below_18
