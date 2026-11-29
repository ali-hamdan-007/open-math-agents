import Mathlib.Data.Nat.Factorization.Basic

open scoped BigOperators

namespace FermatEnum

/-- The successor represented by candidate exponents and ordinary children. -/
def successorProduct (U : Finset ℕ) (a b : ℕ) : ℕ :=
  2 ^ a * 3 ^ b * ∏ p ∈ U, p

private theorem successorProduct_ne_zero {U : Finset ℕ}
    (hprime : ∀ p ∈ U, p.Prime) (a b : ℕ) : successorProduct U a b ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide)))
    (Finset.prod_ne_zero_iff.mpr fun p hp => (hprime p hp).ne_zero)

private theorem ordinaryProduct_factorization {U : Finset ℕ}
    (hprime : ∀ p ∈ U, p.Prime) (q : ℕ) :
    (∏ p ∈ U, p).factorization q = if q ∈ U then 1 else 0 := by
  rw [Nat.factorization_prod_apply (fun p hp => (hprime p hp).ne_zero)]
  calc
    (∑ p ∈ U, p.factorization q) = ∑ p ∈ U, if p = q then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [(hprime p hp).factorization, Finsupp.single_apply]
    _ = _ := by simp

theorem successorProduct_factorization {U : Finset ℕ}
    (hprime : ∀ p ∈ U, p.Prime) (a b q : ℕ) :
    (successorProduct U a b).factorization q =
      (if 2 = q then a else 0) + (if 3 = q then b else 0) + (if q ∈ U then 1 else 0) := by
  have h2 : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have h3 : (3 : ℕ) ^ b ≠ 0 := pow_ne_zero _ (by decide)
  have hU : (∏ p ∈ U, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hprime p hp).ne_zero
  unfold successorProduct
  rw [Nat.factorization_mul (mul_ne_zero h2 h3) hU, Finsupp.add_apply,
    Nat.factorization_mul h2 h3, Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
    Finsupp.single_apply, Finsupp.single_apply, ordinaryProduct_factorization hprime]

/-- The same positive successor cannot encode two different rows when the
ordinary factors are distinct primes greater than three. -/
theorem row_shape_unique {K U V : Finset ℕ} {a b a' b' : ℕ}
    (hprime : ∀ p ∈ K, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hU : U ⊆ K) (hV : V ⊆ K)
    (heq : successorProduct U a b = successorProduct V a' b') :
    U = V ∧ a = a' ∧ b = b' := by
  have hUf := successorProduct_factorization (fun p hp => (hprime p (hU hp)).1) a b
  have hVf := successorProduct_factorization (fun p hp => (hprime p (hV hp)).1) a' b'
  have h2 : 2 ∉ K := fun h => (hprime 2 h).2.1 rfl
  have h3 : 3 ∉ K := fun h => (hprime 3 h).2.2 rfl
  have hval (q : ℕ) := congrArg (fun n : ℕ => n.factorization q) heq
  have ha : a = a' := by
    have h := hval 2
    rw [hUf, hVf] at h
    simpa [show 2 ∉ U from fun hu => h2 (hU hu), show 2 ∉ V from fun hv => h2 (hV hv)] using h
  have hb : b = b' := by
    have h := hval 3
    rw [hUf, hVf] at h
    simpa [show 3 ∉ U from fun hu => h3 (hU hu), show 3 ∉ V from fun hv => h3 (hV hv)] using h
  refine ⟨?_, ha, hb⟩
  ext q
  have h := hval q
  rw [hUf, hVf, ha, hb, Nat.add_right_inj] at h
  by_cases hu : q ∈ U <;> by_cases hv : q ∈ V <;> simp_all

/-- Row uniqueness phrased directly in terms of the enumerated candidate value. -/
theorem row_shape_unique_of_value {K U V : Finset ℕ} {a b a' b' : ℕ}
    (hprime : ∀ p ∈ K, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hU : U ⊆ K) (hV : V ⊆ K)
    (heq : successorProduct U a b - 1 = successorProduct V a' b' - 1) :
    U = V ∧ a = a' ∧ b = b' := by
  have hUnz := successorProduct_ne_zero (fun p hp => (hprime p (hU hp)).1) a b
  have hVnz := successorProduct_ne_zero (fun p hp => (hprime p (hV hp)).1) a' b'
  exact row_shape_unique hprime hU hV (by omega)

end FermatEnum
