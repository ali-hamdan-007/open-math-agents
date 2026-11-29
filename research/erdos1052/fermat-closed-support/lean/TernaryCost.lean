import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

open scoped BigOperators

namespace FermatEnum

/-- Truncate the 3-adic order at four, the full budget of the search. -/
def v3Fast (n : ℕ) : ℕ :=
  if n % 3 ≠ 0 then 0 else if n % 9 ≠ 0 then 1
  else if n % 27 ≠ 0 then 2 else if n % 81 ≠ 0 then 3 else 4

theorem v3Fast_eq_min {n : ℕ} (hn : n ≠ 0) :
    v3Fast n = min 4 (n.factorization 3) := by
  have h1 := Nat.prime_three.pow_dvd_iff_le_factorization (k := 1) hn
  have h2 := Nat.prime_three.pow_dvd_iff_le_factorization (k := 2) hn
  have h3 := Nat.prime_three.pow_dvd_iff_le_factorization (k := 3) hn
  have h4 := Nat.prime_three.pow_dvd_iff_le_factorization (k := 4) hn
  norm_num only [Nat.reducePow, Nat.dvd_iff_mod_eq_zero] at h1 h2 h3 h4
  unfold v3Fast
  split_ifs <;> omega

theorem v3Fast_eq_of_le_four {n : ℕ} (hn : n ≠ 0) (hv : n.factorization 3 ≤ 4) :
    v3Fast n = n.factorization 3 := by rw [v3Fast_eq_min hn, min_eq_right hv]

def remainingBudget (K : Finset ℕ) : ℕ := 4 - ∑ q ∈ K, v3Fast (q+1)

/-- Saturating each successor separately gives the exact remaining budget, even
on branches where the sum of the actual valuations already exceeds four. -/
theorem remainingBudget_eq (K : Finset ℕ) :
    remainingBudget K = 4 - ∑ q ∈ K, (q+1).factorization 3 := by
  classical
  have aux (s : Finset ℕ) :
      min 4 (∑ q ∈ s, v3Fast (q+1)) = min 4 (∑ q ∈ s, (q+1).factorization 3) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert q s h ih =>
      rw [Finset.sum_insert h, Finset.sum_insert h, v3Fast_eq_min (n := q+1) (by omega)]
      omega
  unfold remainingBudget
  have := aux K
  omega

example : v3Fast ((2^89-1)*81) = 4 := by decide
example : v3Fast ((2^89-1)*27) = 3 := by decide
example : v3Fast ((2^89-1)*9) = 2 := by decide
example : v3Fast ((2^89-1)*3) = 1 := by decide
example : v3Fast (2^89-1) = 0 := by decide

end FermatEnum

#print axioms FermatEnum.remainingBudget_eq
