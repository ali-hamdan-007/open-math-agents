import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1

namespace Erdos1052FiveSources

/-- Two powers of a prime come from one factor or two distinct factors. -/
theorem square_dvd_product {ι : Type*} [DecidableEq ι] {p : ℕ} (hp : p.Prime)
    {T : Finset ι} {f : ι → ℕ} (hd : p ^ 2 ∣ T.prod f) :
    (∃ q ∈ T, p ^ 2 ∣ f q) ∨ (∃ q ∈ T, ∃ r ∈ T, q ≠ r ∧ p ∣ f q ∧ p ∣ f r) := by
  have hprod : p ∣ T.prod f := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hd
  obtain ⟨q, hq, hq5⟩ := (hp.prime.dvd_finsetProd_iff f).mp hprod
  by_cases hr : p ∣ (T.erase q).prod f
  · obtain ⟨r, hrT, hr5⟩ := (hp.prime.dvd_finsetProd_iff f).mp hr
    obtain ⟨hrq, hrT⟩ := Finset.mem_erase.mp hrT
    exact Or.inr ⟨q, hq, r, hrT, hrq.symm, hq5, hr5⟩
  · have hc := (hp.coprime_iff_not_dvd.mpr hr).pow_left 2
    rw [← Finset.mul_prod_erase T f hq] at hd
    exact Or.inl ⟨q, hq, hc.dvd_of_dvd_mul_right hd⟩

/-- An odd component contributes to the 5-adic balance exactly in these two cases. -/
theorem five_dvd_component_iff {q e : ℕ} (hc : q.Coprime 5) :
    5 ∣ 1 + q ^ e ↔
      (q % 5 = 4 ∧ e % 2 = 1) ∨ ((q % 5 = 2 ∨ q % 5 = 3) ∧ e % 4 = 2) := by
  have htable : ∀ b < 5, ∀ k < 4, (1 + b ^ k) % 5 = 0 ↔
      (b = 4 ∧ k % 2 = 1) ∨ ((b = 2 ∨ b = 3) ∧ k = 2) := by decide
  have hpow := Nat.pow_totient_mod (k := e) (by decide : 1 < 5) hc
  have hφ : Nat.totient 5 = 4 := by decide
  rw [hφ, Nat.pow_mod q (e % 4)] at hpow
  have hmod : (1 + q ^ e) % 5 = (1 + (q % 5) ^ (e % 4)) % 5 := by
    rw [Nat.add_mod 1 (q ^ e), Nat.add_mod 1 ((q % 5) ^ (e % 4)), hpow]
  rw [Nat.dvd_iff_mod_eq_zero, hmod, htable (q % 5) (by omega) (e % 4) (by omega)]
  omega

/-- The residue classes producing a factor of 25 are encoded by one lift condition. -/
theorem twentyfive_dvd_component_iff {q e : ℕ} (hc : q.Coprime 5) :
    25 ∣ 1 + q ^ e ↔ 5 ∣ 1 + q ^ e ∧
      (5 ∣ e ∨ q % 25 = 24 ∨ q % 25 = 7 ∨ q % 25 = 18) := by
  have htable : ∀ b < 25, ∀ k < 20, (1 + b ^ k) % 25 = 0 ↔
      (1 + b ^ k) % 5 = 0 ∧ (5 ∣ k ∨ b = 24 ∨ b = 7 ∨ b = 18) := by decide
  have hc25 : q.Coprime 25 := hc.pow_right 2
  have hpow := Nat.pow_totient_mod (k := e) (by decide : 1 < 25) hc25
  have hφ : Nat.totient 25 = 20 := by decide
  rw [hφ, Nat.pow_mod q (e % 20)] at hpow
  have hmod25 : (1 + q ^ e) % 25 = (1 + (q % 25) ^ (e % 20)) % 25 := by
    rw [Nat.add_mod 1 (q ^ e), Nat.add_mod 1 ((q % 25) ^ (e % 20)), hpow]
  have hmod5 : (1 + q ^ e) % 5 = (1 + (q % 25) ^ (e % 20)) % 5 :=
    Nat.ModEq.of_dvd (by decide : 5 ∣ 25) hmod25
  rw [Nat.dvd_iff_mod_eq_zero (m := 25) (n := 1 + q ^ e), hmod25, htable (q % 25) (by omega) (e % 20) (by omega),
    Nat.dvd_iff_mod_eq_zero (m := 5) (n := 1 + q ^ e), hmod5]
  omega

/-- The odd components away from 5 account for its entire multiplicity in `n`. -/
theorem five_balance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 8 = 0) (ha_pos : 0 < padicValNat 2 n) (h5 : 5 ∣ n) :
    ∑ q ∈ (n.primeFactors.erase 2).erase 5,
      (1 + q ^ n.factorization q).factorization 5 = n.factorization 5 := by
  have hn : n ≠ 0 := h.2.ne'
  have hfact2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega : n.factorization 2 ≠ 0), hn⟩
  have hprime5 : Nat.Prime 5 := by decide
  have h5pf : 5 ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr
    ⟨by decide, Nat.mem_primeFactors.mpr ⟨hprime5, h5, hn⟩⟩
  have h2zero : (1 + 2 ^ n.factorization 2).factorization 5 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    rw [five_dvd_component_iff (by decide : Nat.Coprime 2 5)]
    omega
  have h5zero : (1 + 5 ^ n.factorization 5).factorization 5 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have he := hprime5.factorization_pos_of_dvd hn h5
    have hd := dvd_pow_self 5 (by omega : n.factorization 5 ≠ 0)
    omega
  have hbal := congrArg (fun t : ℕ => t.factorization 5)
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h)
  change (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 5 =
    (2 * n).factorization 5 at hbal
  rw [Nat.factorization_prod_apply (fun _ _ => by positivity),
    Nat.factorization_mul (by decide : 2 ≠ 0) hn, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬5 ∣ 2), zero_add,
    ← Finset.add_sum_erase _ _ h2pf, ← Finset.add_sum_erase _ _ h5pf] at hbal
  simpa only [h2zero, h5zero, zero_add] using hbal

end Erdos1052FiveSources

#print axioms Erdos1052FiveSources.square_dvd_product
#print axioms Erdos1052FiveSources.five_dvd_component_iff
#print axioms Erdos1052FiveSources.twentyfive_dvd_component_iff
#print axioms Erdos1052FiveSources.five_balance
