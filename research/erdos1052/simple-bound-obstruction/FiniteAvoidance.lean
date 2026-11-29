import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

open scoped BigOperators

namespace SimplePrimeBound

/-- The full product equation determines every odd-prime supply exactly. -/
theorem supply_balance {a c u r : ℕ} {S : Finset ℕ} (hc : c ≠ 0) (hu : u ≠ 0)
    (hr : r.Prime) (hr2 : r ≠ 2) (hS : ∀ p ∈ S, p.Prime)
    (h : u * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p) :
    u.factorization r + (∑ p ∈ S, (1 + p).factorization r) =
      c.factorization r + (if r ∈ S then 1 else 0) := by
  classical
  have hplus : ∀ p ∈ S, 1 + p ≠ 0 := by intros; omega
  have hprod := Finset.prod_ne_zero_iff.mpr hplus
  have hp0 : ∀ p ∈ S, p ≠ 0 := fun p hp => (hS p hp).ne_zero
  have hprod' := Finset.prod_ne_zero_iff.mpr hp0
  have htwo : (2 : ℕ).factorization r = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun hd => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd))
  have hpow : (2 ^ a : ℕ).factorization r = 0 := by simp [Nat.factorization_pow, htwo]
  have hv := congrArg (fun n : ℕ => n.factorization r) h
  change Nat.factorization (u * _) r = Nat.factorization (_ * _) r at hv
  rw [Nat.factorization_mul hu hprod, Nat.factorization_mul (by positivity) hprod',
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) (by positivity),
    Nat.factorization_mul (by positivity : (2 : ℕ)^a ≠ 0) hc] at hv
  simp only [Finsupp.add_apply, htwo, hpow, zero_add,
    Nat.factorization_prod_apply hplus, Nat.factorization_prod_apply hp0] at hv
  convert hv using 1
  congr 1
  rw [Finset.sum_congr rfl (g := fun p : ℕ => if p = r then 1 else 0) (by
    intro p hp
    by_cases he : p = r
    · subst p; simp [hr.factorization_self]
    · simp [he, Nat.factorization_eq_zero_of_not_dvd (fun hd => he (((Nat.prime_dvd_prime_iff_eq hr (hS p hp)).mp hd).symm))])]
  simp

/-- Each prime excised by a prescribed finite sieve has a fixed capacity. -/
theorem fixed_prime_capacity {a c u r : ℕ} {S : Finset ℕ} (hc : c ≠ 0) (hu : u ≠ 0)
    (hr : r.Prime) (hr2 : r ≠ 2) (hS : ∀ p ∈ S, p.Prime)
    (h : u * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p) :
    (S.filter fun p => r ∣ 1 + p).card ≤ c.factorization r + (if r ∈ S then 1 else 0) := by
  classical
  have hs := supply_balance hc hu hr hr2 hS h
  let F := S.filter fun p => r ∣ 1+p
  have hunit := F.card_nsmul_le_sum (fun p => (1+p).factorization r) 1 (by
    intro p hp
    exact hr.factorization_pos_of_dvd (by omega) (Finset.mem_filter.mp hp).2)
  have hsub : (∑ p ∈ F, (1+p).factorization r) ≤ ∑ p ∈ S, (1+p).factorization r :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; omega)
  change F.card ≤ _
  have hcard : F.card ≤ ∑ p ∈ F, (1+p).factorization r := by simpa [nsmul_eq_mul] using hunit
  omega

/-- A finite avoidance condition can reduce the count by only a fixed amount,
for any additional predicate on the primes being counted. -/
theorem remove_finite_avoidance {a c u : ℕ} {S T : Finset ℕ} (P : ℕ → Prop)
    [DecidablePred P] (hc : c ≠ 0) (hu : u ≠ 0) (hS : ∀ p ∈ S, p.Prime)
    (hT : ∀ r ∈ T, r.Prime ∧ r ≠ 2)
    (h : u * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p) :
    (S.filter P).card ≤ (S.filter fun p => P p ∧ ∀ r ∈ T, ¬r ∣ 1+p).card +
      ∑ r ∈ T, (c.factorization r + 1) := by
  classical
  let A := S.filter fun p => P p ∧ ∀ r ∈ T, ¬r ∣ 1+p
  let V := fun r : ℕ => S.filter fun p => r ∣ 1+p
  have hsub : S.filter P ⊆ A ∪ T.biUnion V := by
    intro p hp
    obtain ⟨hpS, hpP⟩ := Finset.mem_filter.mp hp
    by_cases hnone : ∀ r ∈ T, ¬r ∣ 1+p
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpS,hpP,hnone⟩)
    · push Not at hnone
      obtain ⟨r, hrT, hd⟩ := hnone
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r,hrT,Finset.mem_filter.mpr ⟨hpS,hd⟩⟩)
  calc
    _ ≤ (A ∪ T.biUnion V).card := Finset.card_le_card hsub
    _ ≤ A.card + (T.biUnion V).card := Finset.card_union_le _ _
    _ ≤ A.card + ∑ r ∈ T, (V r).card := Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ _ := by
      apply Nat.add_le_add_left
      apply Finset.sum_le_sum
      intro r hrT
      have hr := hT r hrT
      have hh := fixed_prime_capacity hc hu hr.1 hr.2 hS h
      change (S.filter fun p => r ∣ 1+p).card ≤ _
      split at hh <;> omega

/-- A set of simple odd witnesses can mark at most its own cardinality. -/
theorem marked_by_simple_le {a c u : ℕ} {S W : Finset ℕ}
    (hc : c ≠ 0) (hu : u ≠ 0) (hS : ∀ p ∈ S, p.Prime)
    (hW : ∀ r ∈ W, r ∈ S ∧ r ≠ 2 ∧ ¬r ∣ c)
    (h : u * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p) :
    (S.filter fun p => ∃ r ∈ W, r ∣ 1+p).card ≤ W.card := by
  classical
  let V := fun r : ℕ => S.filter fun p => r ∣ 1+p
  have hsub : (S.filter fun p => ∃ r ∈ W, r ∣ 1+p) ⊆ W.biUnion V := by
    intro p hp
    obtain ⟨hpS,r,hr,hd⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_filter.mpr ⟨hpS,hd⟩⟩
  calc
    _ ≤ (W.biUnion V).card := Finset.card_le_card hsub
    _ ≤ ∑ r ∈ W, (V r).card := Finset.card_biUnion_le
    _ ≤ ∑ r ∈ W, 1 := by
      apply Finset.sum_le_sum
      intro r hrW
      obtain ⟨hrs,hr2,hrc⟩ := hW r hrW
      simpa [V,hrs,Nat.factorization_eq_zero_of_not_dvd hrc] using
        fixed_prime_capacity hc hu (hS r hrs) hr2 hS h
    _ = _ := by simp

end SimplePrimeBound
