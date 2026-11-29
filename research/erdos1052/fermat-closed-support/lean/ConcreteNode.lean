import NodeBound
import Lookup
import Pure

open scoped BigOperators

namespace FermatEnum

/-- The checker can compute the bound using only its current known primes, the
remaining ternary budget, and the two enumeration bounds. -/
def nodeUnits (K : Finset ℕ) (remaining lower cutoff : ℕ) : ℕ :=
  let rows := retainedRows K remaining lower cutoff
  let fallback := aboveCutoff (2 ^ 150) lower cutoff (2 ^ 96)
  (∑ p ∈ holes K, holeCap rows (2 ^ 150) fallback p) +
    remaining * paidCap rows (2 ^ 150) fallback +
    ∑ q ∈ purePool lower, lossUnits (2 ^ 150) q

private theorem loss_le_units (q units : ℕ) (h : lossUnits (2 ^ 150) q ≤ units) :
    2 / ((q : ℚ) + 1) ≤ (units : ℚ) / (2 ^ 150 : ℕ) := by
  rw [lossUnits_eq_ceil, ceilDiv_le_iff_le_mul (Nat.succ_pos q)] at h
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h' : 2 * (2 : ℕ) ^ 150 ≤ units * (q + 1) := by
    simpa only [Nat.mul_comm (q + 1) units] using h
  exact_mod_cast h'

/-- Soundness of a concrete terminal-budget prune in the width-79 search. -/
theorem concrete_node_prune (S K : Finset ℕ) (lower cutoff budget num den : ℕ)
    (hK : K ⊆ S)
    (hprime : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (hclosed : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ S, p ∣ q + 1 → p ∈ S)
    (huniq : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ S, ∀ q' ∈ S,
      p ∣ q + 1 → p ∣ q' + 1 → q = q')
    (hsq : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ S, ¬p * p ∣ q + 1)
    (hcost : (∑ q ∈ S, (q + 1).factorization 3) ≤ budget)
    (hunknown : ∀ q ∈ S \ K, lower ≤ q ∧ q < 2 ^ 96)
    (hden : 0 < den)
    (hknown : ((num : ℚ) / den) = ∏ q ∈ K, (1 + 1 / (q : ℚ)))
    (hprune : num * 2 ^ 79 * 2 ^ 150 <
      den * (243 * 2 ^ 72 - 1) *
        (2 ^ 150 - nodeUnits K (budget - ∑ q ∈ K, (q + 1).factorization 3) lower cutoff)) :
    (∏ q ∈ S, (1 + 1 / (q : ℚ))) < 243 / 128 - 1 / 2 ^ 79 := by
  let remaining := budget - ∑ q ∈ K, (q + 1).factorization 3
  let rows := retainedRows K remaining lower cutoff
  let fallback := aboveCutoff (2 ^ 150) lower cutoff (2 ^ 96)
  have hrow (q : ℕ) (hel : nodeRootEligible K lower remaining q) (hqcut : q ≤ cutoff) :
      (⟨q, (q + 1).factorization 3, ordinaryFactors (q + 1)⟩ : Candidate) ∈ rows := by
    obtain ⟨hqp, _, _, hqK, hql, _, ha, hb, hU, hEq⟩ := hel
    exact Finset.mem_filter.mpr ⟨candidate_mem_of_shape ha hb hU
      (Finset.prod_pos fun p hp => (mem_ordinaryFactors.mp hp).1.pos)
      hEq hqK hql hqcut, primeFilter_of_prime hqp⟩
  have hHole (q : ℕ) (hel : nodeRootEligible K lower remaining q)
      (hU : (ordinaryFactors (q + 1)).Nonempty) :
      2 / ((q : ℚ) + 1) ≤ (holeCap rows (2 ^ 150) fallback (leastBottomHole q) : ℚ) /
        (2 ^ 150 : ℕ) := by
    have hrow' := hrow q hel
    obtain ⟨_, _, _, _, hl, hu, _⟩ := hel
    exact loss_le_units q _ (lossUnits_le_holeCap hrow' hU hl hu)
  have hPaid (q : ℕ) (hel : nodeRootEligible K lower remaining q)
      (hU : ordinaryFactors (q + 1) = ∅) (hcharge : 0 < (q + 1).factorization 3) :
      2 / ((q : ℚ) + 1) ≤ (paidCap rows (2 ^ 150) fallback : ℚ) / (2 ^ 150 : ℕ) := by
    have hrow' := hrow q hel
    obtain ⟨_, _, _, _, hl, hu, _⟩ := hel
    exact loss_le_units q _ (lossUnits_le_paidCap hrow' hU hcharge hl hu)
  have hPure (q : ℕ) : 2 / ((q : ℚ) + 1) ≤ (lossUnits (2 ^ 150) q : ℚ) / (2 ^ 150 : ℕ) :=
    loss_le_units q _ le_rfl
  have hAllowance (Q : Finset ℕ) (hQ : ∀ q ∈ Q, nodeRootEligible K lower remaining q ∧
      ordinaryFactors (q + 1) = ∅ ∧ (q + 1).factorization 3 = 0) :
      (∑ q ∈ Q, lossUnits (2 ^ 150) q) ≤ ∑ q ∈ purePool lower, lossUnits (2 ^ 150) q := by
    apply pure_loss_le_pool
    intro q hq
    obtain ⟨hel, hU, hz⟩ := hQ q hq
    obtain ⟨hp, _, _, _, hl, hu, _, _, _, he⟩ := hel
    exact ⟨hp, hl, hu, (q + 1).factorization 2, by simpa [hU, hz] using he⟩
  have h := node_bounded_prune S K lower budget num den
    (holeCap rows (2 ^ 150) fallback) (lossUnits (2 ^ 150))
    (paidCap rows (2 ^ 150) fallback) (∑ q ∈ purePool lower, lossUnits (2 ^ 150) q)
    hK hprime hclosed huniq hsq hcost hunknown hden
    hHole hPaid (fun q _ _ _ => hPure q) hAllowance hprune
  rw [hknown, mul_comm, Finset.prod_sdiff hK] at h
  exact h

end FermatEnum

#print axioms FermatEnum.concrete_node_prune
