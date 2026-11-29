import Generic

/-! Large exact two-adic valuations excluded by inert prime factors of a seed layer. -/

namespace RepeatedComponent

private def sqMod (m : ℕ) : ℕ → ℕ
  | 0 => 5 % m
  | k+1 => (sqMod m k * sqMod m k) % m

private theorem sqMod_eq (m t : ℕ) : sqMod m t = 5^(2^t) % m := by
  induction t with
  | zero => simp [sqMod]
  | succ t ih =>
    rw [sqMod, ih, ← Nat.mul_mod, ← pow_add, ← mul_two, ← pow_succ]

private theorem dvd_of_sqMod {q t : ℕ} (h : sqMod q t + 1 = q) :
    q ∣ 5^(2^t)+1 := by
  apply Nat.dvd_of_mod_eq_zero
  simpa only [sqMod_eq, Nat.mod_add_mod, Nat.mod_self] using congrArg (· % q) h

private theorem not_dvd_of_sqMod {m t : ℕ} (h : (sqMod m t + 1) % m ≠ 0) :
    ¬ m ∣ 5^(2^t)+1 := by
  rw [Nat.dvd_iff_mod_eq_zero]
  simpa only [sqMod_eq, Nat.mod_add_mod] using h

private theorem prime_of_anchor {q t : ℕ} (hpos : 1 < q) (hodd : q % 2 = 1)
    (hsize : q < (2^(t+1))^2) (hd : q ∣ 5^(2^t)+1) : q.Prime := by
  by_contra hprime
  let r := q.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrd : r ∣ q := Nat.minFac_dvd q
  have hr2 : r ≠ 2 := by
    intro h
    rw [h, Nat.dvd_iff_mod_eq_zero] at hrd
    omega
  have hp : Fact r.Prime := ⟨hr⟩
  have hz := (ZMod.natCast_eq_zero_iff (5^(2^t)+1) r).mpr (hrd.trans hd)
  push_cast at hz
  have hpow : (5 : ZMod r)^(2^t) = -1 := eq_neg_of_add_eq_zero_left hz
  have hnon : (5 : ZMod r)^(2^t) ≠ 1 := by
    intro h
    have hz' : ((2:ℕ) : ZMod r) = 0 := by simpa [h, one_add_one_eq_two] using hz
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 r).mp hz'))
  have horderD : orderOf (5 : ZMod r) ∣ 2^(t+1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_succ, pow_mul, hpow]
    simp
  obtain ⟨j, hj, horder⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp horderD
  have hj' : j = t+1 := by
    by_contra hne
    have hle : j ≤ t := by omega
    exact hnon (orderOf_dvd_iff_pow_eq_one.mp (horder ▸ Nat.pow_dvd_pow 2 hle))
  subst j
  have hne : (5 : ZMod r) ≠ 0 := by
    intro hz'
    rw [hz', zero_pow (by positivity : 2^t ≠ 0)] at hpow
    exact neg_ne_zero.mpr one_ne_zero hpow.symm
  have hrs := ZMod.orderOf_dvd_card_sub_one hne
  rw [horder] at hrs
  have hle := Nat.le_of_dvd (by have := hr.two_le; omega : 0 < r-1) hrs
  exact (not_le_of_gt hsize) ((Nat.pow_le_pow_left (by omega : 2^(t+1) ≤ r) 2).trans
    (Nat.minFac_sq_le_self (by omega) hprime))

private theorem lift_anchor {t u e : ℕ} (he : e = 2^t*u) (hu : Odd u) :
    5^(2^t)+1 ∣ 5^e+1 := by
  rw [he, pow_mul]
  simpa using hu.nat_add_dvd_pow_add_pow (5^(2^t)) 1

private theorem exclude_anchor {n q t u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hsim : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2)
    (hfive : 5 ∈ S) (hcard : S.card = 2)
    (he : n.factorization 5 = 2^t*u) (hu : Odd u)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q % 3 = 2)
    (heven : 2^t % 2 = 0) (hseed : q ∣ 5^(2^t)+1) (hsquare : ¬ q^2 ∣ 5^(2^t)+1) :
    False := by
  have hlift := lift_anchor he hu
  have hunique := unique_inert (by decide : Nat.Prime 5) hn hs hsim hfive hcard
    hq hq2 hq3 (by simpa [add_comm] using hseed.trans hlift)
  exact hsquare (square_inert (by decide) (by decide) heven hq hq2 hq3 hseed
    (fun r hr hr2 hr3 hrd => hunique r hr hr2 hr3 (hrd.trans hlift)))

/-- The two-adic valuation of the exponent of 5 cannot equal 19. -/
theorem excludes_level_19 {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hsim : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2)
    (hfive : 5 ∈ S) (hcard : S.card = 2)
    (he : n.factorization 5 = 2^19*u) (hu : Odd u) : False := by
  have hseed : 7340033 ∣ 5^(2^19)+1 := dvd_of_sqMod (by decide +kernel)
  have hprime : Nat.Prime 7340033 := prime_of_anchor (by decide) (by decide) (by decide) hseed
  exact exclude_anchor hn hs hsim hfive hcard he hu hprime (by decide) (by decide)
    (by decide) hseed (not_dvd_of_sqMod (by decide +kernel))

#print axioms excludes_level_19

/-- The two-adic valuation of the exponent of 5 cannot equal 23. -/
theorem excludes_level_23 {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hsim : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2)
    (hfive : 5 ∈ S) (hcard : S.card = 2)
    (he : n.factorization 5 = 2^23*u) (hu : Odd u) : False := by
  have hseed : 167772161 ∣ 5^(2^23)+1 := dvd_of_sqMod (by decide +kernel)
  have hprime : Nat.Prime 167772161 := prime_of_anchor (by decide) (by decide) (by decide) hseed
  exact exclude_anchor hn hs hsim hfive hcard he hu hprime (by decide) (by decide)
    (by decide) hseed (not_dvd_of_sqMod (by decide +kernel))

#print axioms excludes_level_23

/-- The two-adic valuation of the exponent of 5 cannot equal 24. -/
theorem excludes_level_24 {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hsim : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2)
    (hfive : 5 ∈ S) (hcard : S.card = 2)
    (he : n.factorization 5 = 2^24*u) (hu : Odd u) : False := by
  have hseed : 2483027969 ∣ 5^(2^24)+1 := dvd_of_sqMod (by decide +kernel)
  have hprime : Nat.Prime 2483027969 := prime_of_anchor (by decide) (by decide) (by decide) hseed
  exact exclude_anchor hn hs hsim hfive hcard he hu hprime (by decide) (by decide)
    (by decide) hseed (not_dvd_of_sqMod (by decide +kernel))

#print axioms excludes_level_24

/-- The two-adic valuation of the exponent of 5 cannot equal 32. -/
theorem excludes_level_32 {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hsim : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2)
    (hfive : 5 ∈ S) (hcard : S.card = 2)
    (he : n.factorization 5 = 2^32*u) (hu : Odd u) : False := by
  have hseed : 6098853560321 ∣ 5^(2^32)+1 := dvd_of_sqMod (by decide +kernel)
  have hprime : Nat.Prime 6098853560321 := prime_of_anchor (by decide) (by decide) (by decide) hseed
  exact exclude_anchor hn hs hsim hfive hcard he hu hprime (by decide) (by decide)
    (by decide) hseed (not_dvd_of_sqMod (by decide +kernel))

#print axioms excludes_level_32

/-- The two-adic valuation of the exponent of 5 cannot equal 36. -/
theorem excludes_level_36 {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hsim : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2)
    (hfive : 5 ∈ S) (hcard : S.card = 2)
    (he : n.factorization 5 = 2^36*u) (hu : Odd u) : False := by
  have hseed : 2748779069441 ∣ 5^(2^36)+1 := dvd_of_sqMod (by decide +kernel)
  have hprime : Nat.Prime 2748779069441 := prime_of_anchor (by decide) (by decide) (by decide) hseed
  exact exclude_anchor hn hs hsim hfive hcard he hu hprime (by decide) (by decide)
    (by decide) hseed (not_dvd_of_sqMod (by decide +kernel))

#print axioms excludes_level_36

/-- The two-adic valuation of the exponent of 5 cannot equal 40. -/
theorem excludes_level_40 {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hsim : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2)
    (hfive : 5 ∈ S) (hcard : S.card = 2)
    (he : n.factorization 5 = 2^40*u) (hu : Odd u) : False := by
  have hseed : 4186940278571009 ∣ 5^(2^40)+1 := dvd_of_sqMod (by decide +kernel)
  have hprime : Nat.Prime 4186940278571009 := prime_of_anchor (by decide) (by decide) (by decide) hseed
  exact exclude_anchor hn hs hsim hfive hcard he hu hprime (by decide) (by decide)
    (by decide) hseed (not_dvd_of_sqMod (by decide +kernel))

#print axioms excludes_level_40

/-- Level 19 has two explicit distinct inert witnesses. -/
theorem excludes_level_19_two_primes {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hsim : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2)
    (hfive : 5 ∈ S) (hcard : S.card = 2)
    (he : n.factorization 5 = 2^19*u) (hu : Odd u) : False := by
  have hseed₁ : 7340033 ∣ 5^(2^19)+1 := dvd_of_sqMod (by decide +kernel)
  have hseed₂ : 6616514561 ∣ 5^(2^19)+1 := dvd_of_sqMod (by decide +kernel)
  have hp₁ : Nat.Prime 7340033 := prime_of_anchor (by decide) (by decide) (by decide) hseed₁
  have hp₂ : Nat.Prime 6616514561 := prime_of_anchor (by decide) (by decide) (by decide) hseed₂
  have hlift := lift_anchor he hu
  have heq := unique_inert (by decide : Nat.Prime 5) hn hs hsim hfive hcard
    hp₁ (by decide) (by decide) (by simpa [add_comm] using hseed₁.trans hlift)
    6616514561 hp₂ (by decide) (by decide) (hseed₂.trans hlift)
  exact (by decide : (6616514561 : ℕ) ≠ 7340033) heq

#print axioms excludes_level_19_two_primes

end RepeatedComponent
