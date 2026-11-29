import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Positivity

/-! The finite budget for factors of three in the exponent-eleven branch. -/

namespace Erdos1052E11.ThreeBudget

open scoped BigOperators

/-- The simple components together supply at most the eleven available factors of three. -/
theorem three_budget {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (h3P : 3 ∉ P)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∑ p ∈ P, (p + 1).factorization 3 ≤ 11 := by
  have h2pow : (2 ^ (a + 1)).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    exact fun hd => (by decide : ¬ (3 : ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
  have h3pow : (3 ^ 11).factorization 3 = 11 := by
    rw [Nat.prime_three.factorization_pow, Finsupp.single_eq_same]
  have hcore : (2 ^ (a + 1) * 3 ^ 11).factorization 3 = 11 := by
    rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      h2pow, h3pow, zero_add]
  have hP3 : (∏ p ∈ P, p).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    obtain ⟨p, hp, hpd⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff fun q => q).mp hd
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp)).mp hpd
    exact h3P (he.symm ▸ hp)
  have hval := congrArg (fun m : ℕ => m.factorization 3) E
  change ((2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1)).factorization 3 =
    (2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p).factorization 3 at hval
  have hLpos : (∏ p ∈ P, (p + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  have hRpos : (∏ p ∈ P, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hP p hp).ne_zero)
  rw [Nat.factorization_mul (by positivity) hLpos, Finsupp.add_apply,
    Nat.factorization_prod_apply (fun _ _ => by positivity),
    Nat.factorization_mul (by positivity) hRpos, Finsupp.add_apply,
    hcore, hP3, add_zero] at hval
  omega

/-- Once three units are paid inside the fixed support, at most eight remain outside it. -/
theorem residual_three_budget {P F : Finset ℕ} (hF : F ⊆ P)
    (hbudget : ∑ p ∈ P, (p + 1).factorization 3 ≤ 11)
    (hpaid : 3 ≤ ∑ p ∈ F, (p + 1).factorization 3) :
    ∑ p ∈ P \ F, (p + 1).factorization 3 ≤ 8 := by
  have hsplit :
      (∑ p ∈ P \ F, (p + 1).factorization 3) + (∑ p ∈ F, (p + 1).factorization 3) =
      ∑ p ∈ P, (p + 1).factorization 3 := Finset.sum_sdiff hF
  omega

/-- Paying all eleven units leaves every other simple successor prime to three. -/
theorem no_other_positive_sources {P F : Finset ℕ} (hF : F ⊆ P)
    (hbudget : ∑ p ∈ P, (p + 1).factorization 3 ≤ 11)
    (hpaid : 11 ≤ ∑ p ∈ F, (p + 1).factorization 3) :
    ∀ q ∈ P \ F, ¬ 3 ∣ q + 1 := by
  have hsplit :
      (∑ p ∈ P \ F, (p + 1).factorization 3) + (∑ p ∈ F, (p + 1).factorization 3) =
      ∑ p ∈ P, (p + 1).factorization 3 := Finset.sum_sdiff hF
  intro q hq hd
  have hpos := Nat.prime_three.factorization_pos_of_dvd (by positivity : q + 1 ≠ 0) hd
  have hsingle : (q + 1).factorization 3 ≤ ∑ p ∈ P \ F, (p + 1).factorization 3 :=
    Finset.single_le_sum (fun p _ => Nat.zero_le ((p + 1).factorization 3)) hq
  omega

end Erdos1052E11.ThreeBudget

#print axioms Erdos1052E11.ThreeBudget.three_budget
#print axioms Erdos1052E11.ThreeBudget.residual_three_budget
#print axioms Erdos1052E11.ThreeBudget.no_other_positive_sources
