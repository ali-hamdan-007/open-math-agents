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

namespace Erdős1052Packing

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

/-- A fixed subproduct can use any certified lower bound on the final cardinality. -/
theorem packing_of_card_bound (S W : Finset ℕ) (B : ℕ)
    (hW : W ⊆ S) (hB : B ≤ S.card)
    (hsize : ∀ z ∈ S, S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) ≤ 2101 / 2097)
    (hwprod : (2101 : ℚ) / 2097 <
      ∏ z ∈ W, ((z : ℚ) + 1) / ((z : ℚ) - 2 - (B : ℚ))) : False := by
  have hBq : (B : ℚ) ≤ S.card := by exact_mod_cast hB
  have hz (z : ℕ) (hm : z ∈ S) : (S.card : ℚ) + 3 ≤ z := by
    exact_mod_cast hsize z hm
  have hpos (z : ℕ) (hm : z ∈ S) : 0 < (z : ℚ) - 2 - (S.card : ℚ) := by
    linarith [hz z hm]
  have hs0 : (0 : ℚ) ≤ S.card := by positivity
  apply not_lt_of_ge hprod
  refine hwprod.trans_le ?_
  calc
    _ ≤ ∏ z ∈ W, ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := by
      apply Finset.prod_le_prod
      · intro z hm
        exact div_nonneg (by positivity) (by linarith [hpos z (hW hm)])
      · intro z hm
        exact div_le_div_of_nonneg_left (by positivity) (hpos z (hW hm)) (by linarith)
    _ ≤ _ := by
      apply Finset.prod_le_prod_of_subset_of_one_le hW
      · exact fun z hm => div_nonneg (by positivity) (hpos z (hW hm)).le
      · exact fun z hm _ => (one_le_div (hpos z hm)).2 (by linarith)

def modPowers (p : ℕ) (base : ℕ) (es : List ℕ) : ℕ :=
  match es with
  | [] => base % p
  | e :: rest => modPowers p (base ^ e % p) rest

private theorem modPowers_eq (p base : ℕ) (es : List ℕ) :
    modPowers p base es = base ^ es.prod % p := by
  induction es generalizing base with
  | nil => simp [modPowers]
  | cons e es ih => rw [modPowers, ih, ← Nat.pow_mod, List.prod_cons, pow_mul]

/-- This row verifies a half-order certificate without taking a large unreduced power. -/
theorem root_of_row {n p h u : ℕ} (es : List ℕ)
    (hUP : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n = 2^h * u) (hu : Odd u)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : es.prod ∣ u)
    (hmod : modPowers p 2 (2^h :: es) = p - 1) : p ∣ n := by
  obtain ⟨k, rfl⟩ := hd
  have hk : Odd k := (Nat.odd_mul.mp hu).2
  have ha1 : 1 ≤ padicValNat 2 n := by
    rw [ha]
    exact Nat.mul_pos (pow_pos (by decide) _) hu.pos
  have hn := Nat.ordProj_dvd n 2
  rw [Nat.factorization_def n Nat.prime_two] at hn
  have h2n : 2 ∣ n := by
    simpa only [pow_one] using (pow_dvd_pow 2 ha1).trans hn
  apply root hUP h2n hp hp2 (j := 2^h * es.prod) (k := k) _ hk
  · apply Nat.dvd_iff_mod_eq_zero.mpr
    rw [modPowers_eq, List.prod_cons] at hmod
    rw [Nat.add_mod, hmod, Nat.mod_eq_of_lt hp.one_lt, Nat.sub_add_cancel hp.one_lt.le,
      Nat.mod_self]
  · simpa only [Nat.mul_assoc] using ha

/-- A known prime divisor of n is repeated when its successor has an absent odd prime divisor. -/
theorem repeated_of_absent_successor {n p q : ℕ} {S : Finset ℕ}
    (hUP : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqp : q ∣ p + 1) (hqn : ¬ q ∣ n) :
    p ∈ S := by
  by_contra hps
  have hd := component_dvd hUP hp hpn
  rw [simple hUP hS hp hp2 hps hpn, pow_one] at hd
  exact hqn (odd_prime_dvd hq hq2 (hqp.trans hd))

/-- A second successor source for a prime of exponent one forces repetition in the first. -/
theorem repeated_of_paid_successor {n p q r : ℕ} {S : Finset ℕ}
    (hUP : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqn : q ∣ n) (hqs : q ∉ S)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrs : r ∉ S) (hpr : p ≠ q)
    (hrp : r ∣ p + 1) (hrq : r ∣ q + 1) :
    p ∈ S := by
  classical
  by_contra hps
  have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨hp, hpn, hUP.2.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨hq, hqn, hUP.2.ne'⟩
  have hd := Finset.prod_dvd_prod_of_subset _ _ (fun t => 1 + t ^ n.factorization t) hsub
  simp only [Finset.mem_singleton, hpr, not_false_eq_true, Finset.prod_insert,
    Finset.prod_singleton, prod_eq_two_mul hUP, simple hUP hS hp hp2 hps hpn,
    simple hUP hS hq hq2 hqs hqn, pow_one] at hd
  have hr2d : r^2 ∣ 2*n := by
    rw [sq]
    exact (Nat.mul_dvd_mul (by simpa only [add_comm] using hrp : r ∣ 1+p)
      (by simpa only [add_comm] using hrq : r ∣ 1+q)).trans hd
  have hcop : (r^2).Coprime 2 := by
    have hcop' := (Nat.coprime_primes hr Nat.prime_two).2 hr2
    exact hcop'.pow_left 2
  exact hrs ((hS r).mpr ⟨hr, hr2, hcop.dvd_of_dvd_mul_left hr2d⟩)

#print axioms Erdős1052Packing.packing_of_card_bound
#print axioms Erdős1052Packing.root_of_row
#print axioms Erdős1052Packing.repeated_of_absent_successor
#print axioms Erdős1052Packing.repeated_of_paid_successor


set_option exponentiation.threshold 512 in
set_option maxHeartbeats 1000000 in
/-- The H3 hypotheses exclude odd multiples of 12987 in the h=8 branch. -/
theorem h8_12987_impossible {n k : ℕ}
    (hUP : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n = 2^8 * (12987*k)) (hk : Odd k)
    (S : Finset ℕ)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hsize : ∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p)
    (hprod : ∏ z ∈ S, ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) ≤ 2101 / 2097)
    (h19 : 19 ∣ n)
    (hsieve : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) :
    False := by
  have hu : Odd (12987*k) := (by decide : Odd (12987 : ℕ)).mul hk
  have seed (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (es : List ℕ)
      (hd : es.prod ∣ 12987) (hm : modPowers p 2 (256 :: es) = p - 1) : p ∣ n :=
    root_of_row es hUP ha hu hp hp2 (hd.trans (dvd_mul_right 12987 k)) hm
  have absent {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
      (es : List ℕ) (hd : es.prod ∣ 12987) (hm : modPowers p 2 (256 :: es) = p - 1)
      (hq : q.Prime) (hq2 : q ≠ 2) (hqlt : q < 2100) (hqp : q ∣ p + 1)
      (hbad : ¬ (q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)) :
      p ∈ S := by
    exact repeated_of_absent_successor hUP hS hp hp2 (seed p hp hp2 es hd hm) hq hq2 hqp
      (fun hqn => hbad (hsieve q hq hqn hqlt))
  have paid {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
      (es : List ℕ) (hd : es.prod ∣ 12987) (hm : modPowers p 2 (256 :: es) = p - 1)
      (hp19 : p ≠ 19) (h5p : 5 ∣ p + 1) : p ∈ S := by
    have h19s : 19 ∉ S := fun hs => (by decide : ¬ 128 ≤ 19) (hsize 19 hs).1
    have h5s : 5 ∉ S := fun hs => (by decide : ¬ 128 ≤ 5) (hsize 5 hs).1
    exact repeated_of_paid_successor hUP hS hp hp2 (seed p hp hp2 es hd hm)
      (by norm_num : Nat.Prime 19) (by decide) h19 h19s
      (by norm_num : Nat.Prime 5) (by decide) h5s hp19 h5p (by decide)
  let W : Finset ℕ := {13313, 37889, 39937, 101377, 119809, 151553, 795649, 1437697, 1704961, 3068929}
  have hWS : W ⊆ S := by
    intro p hp
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absent (p := 13313) (q := 317) (by norm_num) (by decide) [13] (by decide)
        (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    · exact absent (p := 37889) (q := 421) (by norm_num) (by decide) [37] (by decide)
        (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    · exact absent (p := 39937) (q := 1051) (by norm_num) (by decide) [13] (by decide)
        (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    · exact absent (p := 101377) (q := 173) (by norm_num) (by decide) [3, 3] (by decide)
        (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    · exact paid (p := 119809) (by norm_num) (by decide) [3, 3, 13] (by decide)
        (by decide +kernel) (by decide) (by decide)
    · exact absent (p := 151553) (q := 13) (by norm_num) (by decide) [37] (by decide)
        (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    · exact paid (p := 795649) (by norm_num) (by decide) [3, 37] (by decide)
        (by decide +kernel) (by decide) (by decide)
    · exact absent (p := 1437697) (q := 449) (by norm_num) (by decide) [3, 3, 3, 13] (by decide)
        (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    · exact absent (p := 1704961) (q := 193) (by norm_num) (by decide) [37] (by decide)
        (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    · exact paid (p := 3068929) (by norm_num) (by decide) [3, 3, 3, 13, 37] (by decide)
        (by decide +kernel) (by decide) (by decide)

  have hcard : 10 ≤ S.card := (show 10 = W.card by decide).le.trans (Finset.card_le_card hWS)
  refine packing_of_card_bound S W 10 hWS hcard (fun p hp => (hsize p hp).2) hprod ?_
  norm_num [W, Finset.prod_insert, Finset.prod_singleton]

end Erdős1052Packing

#print axioms Erdős1052Packing.h8_12987_impossible

namespace Erdős1052Packing

private theorem one_add_sum_le_product (W : Finset ℕ) (f : ℕ → ℚ)
    (hf : ∀ z ∈ W, 0 ≤ f z) :
    1 + ∑ z ∈ W, f z ≤ ∏ z ∈ W, (1 + f z) := by
  classical
  induction W using Finset.induction_on with
  | empty => simp
  | @insert a W ha ih =>
    have hfa := hf a (Finset.mem_insert_self a W)
    have hWf z (hz : z ∈ W) := hf z (Finset.mem_insert_of_mem hz)
    have hsum : 0 ≤ ∑ z ∈ W, f z := Finset.sum_nonneg hWf
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    calc
      _ ≤ (1 + f a) * (1 + ∑ z ∈ W, f z) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih hWf) (by linarith)

/-- A lower bound on cardinality and an excess reciprocal mass certify an obstruction. -/
theorem packing_of_reciprocal_mass (S W : Finset ℕ) (B : ℕ)
    (hW : W ⊆ S) (hB : B ≤ S.card)
    (hsize : ∀ z ∈ S, S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) ≤ 2101 / 2097)
    (hmass : (4 : ℚ) / 2097 < ((B : ℚ) + 3) * ∑ z ∈ W, (1 / ((z : ℚ) + 1))) :
    False := by
  apply packing_of_card_bound S W B hW hB hsize hprod
  let f (z : ℕ) : ℚ := ((B : ℚ) + 3) / ((z : ℚ) + 1)
  have hfn : ∀ z ∈ W, 0 ≤ f z := by
    intro z _
    dsimp [f]
    positivity
  have hmass' : (4 : ℚ) / 2097 < ∑ z ∈ W, f z := by
    convert hmass using 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    simp [f, div_eq_mul_inv]
  have hBq : (B : ℚ) ≤ S.card := by exact_mod_cast hB
  have hB0 : (0 : ℚ) ≤ B := by positivity
  calc
    (2101 : ℚ) / 2097 < 1 + ∑ z ∈ W, f z := by linarith
    _ ≤ ∏ z ∈ W, (1 + f z) := one_add_sum_le_product _ _ hfn
    _ ≤ _ := by
      apply Finset.prod_le_prod
      · exact fun z hz => by linarith [hfn z hz]
      · intro z hz
        have hh : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hsize z (hW hz)
        have hden : 0 < (z : ℚ) - 2 - (B : ℚ) := by linarith
        have hratio : ((z : ℚ) + 1) / ((z : ℚ) - 2 - (B : ℚ)) =
            1 + ((B : ℚ) + 3) / ((z : ℚ) - 2 - (B : ℚ)) := by
          field_simp
          ring
        rw [hratio]
        apply add_le_add_right
        exact div_le_div_of_nonneg_left (by linarith) hden (by linarith)

end Erdős1052Packing

#print axioms Erdős1052Packing.packing_of_reciprocal_mass
