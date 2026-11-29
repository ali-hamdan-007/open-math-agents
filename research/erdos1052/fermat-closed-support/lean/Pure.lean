import PrimeFilter
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

namespace FermatEnum

/-- All possible pure bottoms below 2^96 whose index is still allowed. -/
def purePool (lower : ℕ) : Finset ℕ :=
  ((Finset.range 97).image fun e => 2^e - 1).filter
    (fun n => lower ≤ n ∧ primeFilter n = true)

theorem pure_mem_pool {n e lower : ℕ} (hp : n.Prime) (hl : lower ≤ n)
    (hb : n < 2^96) (he : n+1 = 2^e) : n ∈ purePool lower := by
  have hpow : (2:ℕ)^e ≤ 2^96 := by omega
  have hemax : e ≤ 96 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_image.mpr ⟨e, Finset.mem_range.mpr (by omega), ?_⟩,
    hl, primeFilter_of_prime hp⟩
  omega

theorem pure_loss_le_pool (roots : Finset ℕ) (units : ℕ → ℕ) (lower : ℕ)
    (hmem : ∀ n ∈ roots, n.Prime ∧ lower ≤ n ∧ n < 2^96 ∧ ∃ e, n+1=2^e) :
    (∑ n ∈ roots, units n) ≤ ∑ n ∈ purePool lower, units n := by
  apply Finset.sum_le_sum_of_subset
  intro n hn
  obtain ⟨hp, hl, hb, e, he⟩ := hmem n hn
  exact pure_mem_pool hp hl hb he

end FermatEnum

#print axioms FermatEnum.pure_loss_le_pool
