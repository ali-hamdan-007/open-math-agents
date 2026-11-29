import ErasedTwoBalance
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Factorial.BigOperators

/-! The residual support must have a vertex exponential in the Fermat index. -/
namespace FermatPredecessorIndex
open Finset

theorem residual_two_cost_le_ceiling {T : Finset ℕ} {M : ℕ} (cap : ∀p∈T,p≤M) :
    (∑p∈T,(p+1).factorization 2) ≤ M := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have subset : T⊆range (M+1) := fun p hp => mem_range.mpr (by have := cap p hp; omega)
  have small := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => (p+1).factorization 2)
    subset (by intros; omega)
  have full : (∑p∈range (M+1),(p+1).factorization 2)=(M+1).factorial.factorization 2 := by
    rw [Nat.factorial_eq_prod_range_add_one, Nat.factorization_prod_apply
      (fun p (_ : p∈range (M+1)) => Nat.succ_ne_zero p)]
  rw [full,Nat.factorization_def _ Nat.prime_two] at small
  have bound := padicValNat_factorial_lt_of_ne_zero 2 (Nat.succ_ne_zero M)
  exact Nat.le_of_lt_succ (small.trans_lt bound)

theorem index_le_residual_ceiling {a k z w M : ℕ} {Q : Finset ℕ} (apos : 0<a)
    (shape : a+1=2^k) (valid : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^a+1)*8192*(∏p∈Q,(p+1))=2^(a+1)*6561*(∏p∈Q,p))
    (zm : z∈Q) (wm : w∈Q) (zw : z≠w)
    (zr : z%8=1 ∨ z%8=3) (wr : w%8=1 ∨ w%8=3)
    (cap : ∀p∈((Q.erase z).erase w),p≤M) : 2^k≤M+17 := by
  have costs := erased_index_candidates apos shape valid E zm wm zw zr wr
  have maxCost := residual_two_cost_le_ceiling cap
  dsimp only at costs
  omega

end FermatPredecessorIndex

#print axioms FermatPredecessorIndex.index_le_residual_ceiling
