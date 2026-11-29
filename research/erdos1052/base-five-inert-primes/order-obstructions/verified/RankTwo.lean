import Generic
import Mathlib.Tactic.NormNum.Prime

/-! Two explicit excluded odd-part divisors for the rank-two branch of Erdős 1052. -/

namespace RepeatedComponent

set_option exponentiation.threshold 4000

private theorem lift_factor {a d u q : ℕ} (hu : Odd u) (hd : d ∣ u)
    (h : q ∣ 5^(a*d)+1) : q ∣ 5^(a*u)+1 := by
  obtain ⟨k, rfl⟩ := hd
  have hk : Odd k := (Nat.odd_mul.mp hu).2
  rw [← mul_assoc, pow_mul]
  exact h.trans (by simpa using hk.nat_add_dvd_pow_add_pow (5^(a*d)) 1)

private theorem exclude_product {n a u q r d₁ d₂ : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hsim : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2)
    (hfive : 5 ∈ S) (hcard : S.card = 2)
    (he : n.factorization 5 = a*u) (hu : Odd u)
    (hq : q.Prime) (hq₂ : q ≠ 2) (hq₃ : q % 3 = 2)
    (hr : r.Prime) (hr₂ : r ≠ 2) (hr₃ : r % 3 = 2) (hne : r ≠ q)
    (hseedq : q ∣ 5^(a*d₁)+1) (hseedr : r ∣ 5^(a*d₂)+1) :
    ¬ d₁*d₂ ∣ u := by
  intro hd
  have hqfull := lift_factor hu ((dvd_mul_right d₁ d₂).trans hd) hseedq
  have hrfull := lift_factor hu ((dvd_mul_left d₂ d₁).trans hd) hseedr
  have hqfull' : q ∣ 1+5^(n.factorization 5) := by
    rw [he, add_comm]
    exact hqfull
  have hrfull' : r ∣ 5^(n.factorization 5)+1 := by
    rwa [he]
  exact hne (unique_inert (by decide : Nat.Prime 5) hn hs hsim hfive hcard
    hq hq₂ hq₃ hqfull' r hr hr₂ hr₃ hrfull')

/-- The odd part of the exponent of 5 is not divisible by 568861 when its
exact two-adic valuation is one. -/
theorem excludes_568861 {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hsim : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2)
    (hfive : 5 ∈ S) (hcard : S.card = 2)
    (he : n.factorization 5 = 2*u) (hu : Odd u) :
    ¬ 568861 ∣ u :=
  exclude_product (q := 2477) (r := 3677) (d₁ := 619) (d₂ := 919)
    hn hs hsim hfive hcard he hu
    (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
    (by decide) (by apply Nat.dvd_iff_mod_eq_zero.mpr; decide +kernel)
    (by apply Nat.dvd_iff_mod_eq_zero.mpr; decide +kernel)

/-- The odd part of the exponent of 5 is not divisible by 328609 when its
exact two-adic valuation is two. -/
theorem excludes_328609 {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hsim : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2)
    (hfive : 5 ∈ S) (hcard : S.card = 2)
    (he : n.factorization 5 = 4*u) (hu : Odd u) :
    ¬ 328609 ∣ u :=
  exclude_product (q := 2777) (r := 7577) (d₁ := 347) (d₂ := 947)
    hn hs hsim hfive hcard he hu
    (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
    (by decide) (by apply Nat.dvd_iff_mod_eq_zero.mpr; decide +kernel)
    (by apply Nat.dvd_iff_mod_eq_zero.mpr; decide +kernel)

#print axioms excludes_568861
#print axioms excludes_328609

end RepeatedComponent
