import OMAReductions.R_Erdos1052_erdos_1052_R1
/-! The product obstruction for odd multiples of 13440 in the Erdős 1052 H3 branch. -/

namespace Erdős1052Packing

theorem incompatible
    (S : Finset ℕ)
    (hsize : ∀ z ∈ S, S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) ≤ 2101 / 2097)
    (hsub : ({7681, 10753, 17921, 161281} : Finset ℕ) ⊆ S) : False := by
  let W : Finset ℕ := {7681, 10753, 17921, 161281}
  have hcard : 4 ≤ S.card := by
    calc
      4 = W.card := by decide
      _ ≤ S.card := Finset.card_le_card hsub
  have hcardQ : (4 : ℚ) ≤ S.card := by exact_mod_cast hcard
  have hzQ (z : ℕ) (hz : z ∈ S) : (S.card : ℚ) + 3 ≤ z := by
    exact_mod_cast hsize z hz
  have hdenom (z : ℕ) (hz : z ∈ S) : 0 < (z : ℚ) - 2 - (S.card : ℚ) := by
    linarith [hzQ z hz]
  have hfixed :
      (2101 : ℚ) / 2097 < ∏ z ∈ W, ((z : ℚ) + 1) / ((z : ℚ) - 6) := by
    change (2101 : ℚ) / 2097 <
      ∏ z ∈ ({7681, 10753, 17921, 161281} : Finset ℕ), ((z : ℚ) + 1) / ((z : ℚ) - 6)
    norm_num [Finset.prod_insert, Finset.prod_singleton]
  exact (not_lt_of_ge hprod) <| calc
    (2101 : ℚ) / 2097 < ∏ z ∈ W, ((z : ℚ) + 1) / ((z : ℚ) - 6) := hfixed
    _ ≤ ∏ z ∈ W, ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := by
      apply Finset.prod_le_prod
      · intro z hz
        have := hzQ z (hsub hz)
        apply div_nonneg
        · positivity
        · linarith
      · intro z hz
        apply div_le_div_of_nonneg_left (by positivity) (hdenom z (hsub hz))
        linarith
    _ ≤ ∏ z ∈ S, ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := by
      apply Finset.prod_le_prod_of_subset_of_one_le hsub
      · exact fun z hz => div_nonneg (by positivity) (hdenom z (hsub hz)).le
      · intro z hz _
        exact (one_le_div (hdenom z hz)).2 (by linarith [show (0 : ℚ) ≤ S.card by positivity])


open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private theorem component_dvd {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) : p ^ n.factorization p + 1 ∣ 2 * n := by
  have hm := Nat.mem_primeFactors.mpr ⟨hp, hpn, h.2.ne'⟩
  rw [← prod_eq_two_mul h]
  simpa only [add_comm] using
    Finset.dvd_prod_of_mem (fun r => r ^ n.factorization r + 1) hm

private theorem simple {n p : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hp : p.Prime) (h2 : p ≠ 2) (hpS : p ∉ S) (hpn : p ∣ n) :
    n.factorization p = 1 := by
  have hpos := hp.factorization_pos_of_dvd h.2.ne' hpn
  have hsmall : ¬ 2 ≤ n.factorization p := by
    intro hv
    exact hpS ((hS p).mpr ⟨hp,h2,(hp.pow_dvd_iff_le_factorization h.2.ne').mpr hv⟩)
  omega

private theorem odd_prime_dvd {n q : ℕ} (hq : q.Prime) (h2 : q ≠ 2)
    (hd : q ∣ 2 * n) : q ∣ n :=
  (hq.dvd_mul.mp hd).resolve_left fun hc =>
    h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hc)

private theorem root {n q j k : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h2n : 2 ∣ n) (hq : q.Prime) (h2 : q ≠ 2)
    (he : padicValNat 2 n = j*k) (hk : Odd k) (hd : q ∣ 2^j+1) : q ∣ n := by
  have hl := hk.nat_add_dvd_pow_add_pow (2^j) 1
  rw [one_pow, ← pow_mul, ← he] at hl
  have hc := component_dvd h Nat.prime_two h2n
  rw [Nat.factorization_def n Nat.prime_two] at hc
  exact odd_prime_dvd hq h2 ((hd.trans hl).trans hc)


private theorem prime_7681 : Nat.Prime 7681 := by
  norm_num

set_option exponentiation.threshold 8192 in
private theorem divides_7681 : 7681 ∣ 2^1920+1 := by
  apply Nat.dvd_iff_mod_eq_zero.mpr
  decide +kernel


private theorem prime_10753 : Nat.Prime 10753 := by
  norm_num

set_option exponentiation.threshold 8192 in
private theorem divides_10753 : 10753 ∣ 2^896+1 := by
  apply Nat.dvd_iff_mod_eq_zero.mpr
  decide +kernel


private theorem prime_17921 : Nat.Prime 17921 := by
  norm_num

set_option exponentiation.threshold 8192 in
private theorem divides_17921 : 17921 ∣ 2^4480+1 := by
  apply Nat.dvd_iff_mod_eq_zero.mpr
  decide +kernel


private theorem prime_161281 : Nat.Prime 161281 := by
  norm_num

set_option exponentiation.threshold 8192 in
private theorem divides_161281 : 161281 ∣ 2^4480+1 := by
  apply Nat.dvd_iff_mod_eq_zero.mpr
  decide +kernel

theorem forced_membership {n k : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (he : padicValNat 2 n = 13440*k) (hk : Odd k)
    (S : Finset ℕ)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (h23 : ¬ 23 ∣ n) (h283 : ¬ 283 ∣ n) (h29 : ¬ 29 ∣ n) (h11 : ¬ 11 ∣ n) :
    ({7681, 10753, 17921, 161281} : Finset ℕ) ⊆ S := by
  have h2n : 2 ∣ n := by
    have hd := Nat.ordProj_dvd n 2
    rw [Nat.factorization_def n Nat.prime_two] at hd
    have ha : 1 ≤ padicValNat 2 n := by
      rw [he]
      exact Nat.mul_pos (by decide) hk.pos
    simpa only [pow_one] using (pow_dvd_pow 2 ha).trans hd
  have hd1 := root h h2n prime_7681 (by decide)
    (show padicValNat 2 n = 1920*(7*k) by rw [← Nat.mul_assoc]; exact he) ((by decide : Odd (7 : ℕ)).mul hk)
    divides_7681
  have hd2 := root h h2n prime_10753 (by decide)
    (show padicValNat 2 n = 896*(15*k) by rw [← Nat.mul_assoc]; exact he) ((by decide : Odd (15 : ℕ)).mul hk)
    divides_10753
  have hd3 := root h h2n prime_17921 (by decide)
    (show padicValNat 2 n = 4480*(3*k) by rw [← Nat.mul_assoc]; exact he) ((by decide : Odd (3 : ℕ)).mul hk)
    divides_17921
  have hd4 := root h h2n prime_161281 (by decide)
    (show padicValNat 2 n = 4480*(3*k) by rw [← Nat.mul_assoc]; exact he) ((by decide : Odd (3 : ℕ)).mul hk)
    divides_161281
  have direct {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n)
      (hq : q.Prime) (hq2 : q ≠ 2) (hqp : q ∣ p+1) (hqn : ¬ q ∣ n) : p ∈ S := by
    by_contra hpS
    have hd := component_dvd h hp hpn
    rw [simple h hS hp hp2 hpS hpn, pow_one] at hd
    exact hqn (odd_prime_dvd hq hq2 (hqp.trans hd))
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact direct prime_7681 (by decide) hd1 (by norm_num) (by decide) (by decide) h23
  · exact direct prime_10753 (by decide) hd2 (by norm_num) (by decide) (by decide) h283
  · exact direct prime_17921 (by decide) hd3 (by norm_num) (by decide) (by decide) h29
  · exact direct prime_161281 (by decide) hd4 (by norm_num) (by decide) (by decide) h11

theorem odd_multiple_13440_impossible {n k : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (he : padicValNat 2 n = 13440*k) (hk : Odd k)
    (S : Finset ℕ)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hsize : ∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p)
    (hprod : ∏ z ∈ S, ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) ≤ 2101 / 2097)
    (hsieve : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) :
    False := by
  have h23 : ¬ 23 ∣ n := by
    intro hd
    have hh := hsieve 23 (by norm_num) hd (by decide)
    norm_num at hh
  have h283 : ¬ 283 ∣ n := by
    intro hd
    have hh := hsieve 283 (by norm_num) hd (by decide)
    norm_num at hh
  have h29 : ¬ 29 ∣ n := by
    intro hd
    have hh := hsieve 29 (by norm_num) hd (by decide)
    norm_num at hh
  have h11 : ¬ 11 ∣ n := by
    intro hd
    have hh := hsieve 11 (by norm_num) hd (by decide)
    norm_num at hh
  have hcard p hp := (hsize p hp).2
  exact incompatible S hcard hprod <|
    forced_membership h he hk S hS h23 h283 h29 h11

end Erdős1052Packing

#print axioms Erdős1052Packing.incompatible
#print axioms Erdős1052Packing.forced_membership
#print axioms Erdős1052Packing.odd_multiple_13440_impossible
