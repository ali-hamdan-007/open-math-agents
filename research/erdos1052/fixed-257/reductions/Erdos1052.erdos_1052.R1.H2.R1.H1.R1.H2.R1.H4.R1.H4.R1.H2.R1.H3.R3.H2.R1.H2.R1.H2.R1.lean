import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H2_R1
import Mathlib.NumberTheory.Fermat

-- Credit: @ali-hamdan-007 (model gpt-6.2-astra)
/-! At fixed repeated-prime exponent, the component at 257 rules out the first
five possible 2-adic valuations. A reciprocal-sum chain estimate motivates
the finite support lemma H1. H2 and H3 address its two disjoint prime supports. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private theorem component_dvd {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) : p ^ n.factorization p + 1 ∣ 2 * n := by
  have hm := Nat.mem_primeFactors.mpr ⟨hp, hpn, h.2.ne'⟩
  rw [← prod_eq_two_mul h]
  simpa only [add_comm] using
    Finset.dvd_prod_of_mem (fun r => r ^ n.factorization r + 1) hm

private theorem simple {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 257)
    (hp : p.Prime) (h2 : p ≠ 2) (h257 : p ≠ 257) (hpn : p ∣ n) :
    n.factorization p = 1 := by
  have hpos := hp.factorization_pos_of_dvd h.2.ne' hpn
  have hsmall : ¬ 2 ≤ n.factorization p := by
    intro hv
    exact h257 ((hS p).mp ⟨hp,h2,(hp.pow_dvd_iff_le_factorization h.2.ne').mpr hv⟩)
  omega

/-- A factor of a source at an odd multiple of an exponent is inherited by n. -/
private theorem root {n p q j k : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : q.Prime) (h2 : q ≠ 2)
    (he : n.factorization p = j*k) (hk : Odd k) (hd : q ∣ p^j+1) : q ∣ n := by
  have hl := hk.nat_add_dvd_pow_add_pow (p^j) 1
  rw [one_pow, ← pow_mul, ← he] at hl
  have hn := (hd.trans hl).trans (component_dvd h hp hpn)
  exact (hq.dvd_mul.mp hn).resolve_left fun hc =>
    h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hc)

/-- On the single repeated odd prime 257 branch, 32 dividing its exponent
forces 64 to divide it. -/
private theorem sixtyfour_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 257)
    (he : n.factorization 257 % 32 = 0) : 64 ∣ n.factorization 257 := by
  by_contra hn
  have hzn : 257 ∣ n := (dvd_pow_self 257 (by decide : 2 ≠ 0)).trans (((hS 257).mpr rfl).2.2)
  have hs : n.factorization 257 = 32*(2*(n.factorization 257/64)+1) := by omega
  have hk : Odd (2*(n.factorization 257/64)+1) := ⟨_, rfl⟩
  have hp : Nat.Prime 65537 := by norm_num
  have hq := root h (by norm_num : Nat.Prime 257) hzn hp (by decide) hs hk
    (by decide : 65537 ∣ 257^32+1)
  have hd := component_dvd h hp hq
  rw [simple h hS hp (by decide) (by decide) hq,pow_one] at hd
  have H : 9 ∣ 2*n := (by decide : 9 ∣ 65537+1).trans hd
  have H' : 9 ∣ n := (by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left H
  have bad := (hS 3).mp ⟨by norm_num,by decide,by simpa using H'⟩
  exact (by decide : 3 ≠ 257) bad



private theorem two_sources {n p q r : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 257)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpz : p ≠ 257) (hpn : p ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ 257) (hqn : q ∣ n)
    (hne : p ≠ q) (hr : r ∣ p+1) (hs : r ∣ q+1) : r^2 ∣ 2*n := by
  have hsub : ({p,q} : Finset ℕ) ⊆ n.primeFactors := by
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact Nat.mem_primeFactors.mpr ⟨hp,hpn,h.2.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨hq,hqn,h.2.ne'⟩
  have H := Finset.prod_dvd_prod_of_subset _ _ (fun t => 1+t^n.factorization t) hsub
  simp only [Finset.mem_singleton, hne, not_false_eq_true, Finset.prod_insert,
    Finset.prod_singleton, prod_eq_two_mul h, simple h hS hp hp2 hpz hpn,
    simple h hS hq hq2 hqz hqn, pow_one] at H
  rw [sq]
  exact (Nat.mul_dvd_mul (by simpa [add_comm] using hr : r ∣ 1+p)
    (by simpa [add_comm] using hs : r ∣ 1+q)).trans H

set_option maxRecDepth 4096 in
private theorem exponent_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 257)
    (he : n.factorization 257 % 32 = 0) (h5 : 5 ∣ n) (h19 : 19 ∣ n) :
    1024 ∣ n.factorization 257 := by
  have h64 := sixtyfour_dvd h hS he
  have hzn : 257 ∣ n := (dvd_pow_self 257 (by decide : 2 ≠ 0)).trans (((hS 257).mpr rfl).2.2)
  have source (q j k : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
      (E : n.factorization 257 = j*(2*k+1)) (D : q ∣ 257^j+1) : q ∣ n :=
    root h (by norm_num : Nat.Prime 257) hzn hq hq2 E ⟨k,rfl⟩ D
  have no3 (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hpz : p ≠ 257)
      (hp5 : p ≠ 5) (d : p ∣ n) (h3 : 3 ∣ p+1) : False := by
    have H := two_sources h hS hp hp2 hpz d (by norm_num : Nat.Prime 5)
      (by decide) (by decide) h5 hp5 h3 (by decide)
    have H' : 3^2 ∣ n := (by decide : Nat.Coprime (3^2) 2).dvd_of_dvd_mul_left H
    have H'' := (hS 3).mp ⟨by norm_num,by decide,H'⟩
    exact (by decide : 3 ≠ 257) H''
  have no5 (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hpz : p ≠ 257)
      (hp19 : p ≠ 19) (d : p ∣ n) (hf : 5 ∣ p+1) : False := by
    have H := two_sources h hS hp hp2 hpz d (by norm_num : Nat.Prime 19)
      (by decide) (by decide) h19 hp19 hf (by decide)
    have H' : 5^2 ∣ n := (by decide : Nat.Coprime (5^2) 2).dvd_of_dvd_mul_left H
    have H'' := (hS 5).mp ⟨by norm_num,by decide,H'⟩
    exact (by decide : 5 ≠ 257) H''
  have h128 : 128 ∣ n.factorization 257 := by
    by_contra hn
    have E : n.factorization 257 = 64*(2*(n.factorization 257/128)+1) := by omega
    have P : Nat.Prime 769 := by norm_num
    have Q := source 769 64 _ P (by decide) E (by decide)
    exact no5 769 P (by decide) (by decide) (by decide) Q (by decide)
  have h256 : 256 ∣ n.factorization 257 := by
    by_contra hn
    have E : n.factorization 257 = 128*(2*(n.factorization 257/256)+1) := by omega
    have P : Nat.Prime 7681 := by norm_num
    have Q := source 7681 128 _ P (by decide) E (by decide)
    have HD := component_dvd h P Q
    rw [simple h hS P (by decide) (by decide) Q,pow_one] at HD
    have HH : 23 ∣ 2*n := (by decide : 23 ∣ 7681+1).trans HD
    have D : 23 ∣ n := (by decide : Nat.Coprime 23 2).dvd_of_dvd_mul_left HH
    exact no3 23 (by norm_num) (by decide) (by decide) (by decide) D (by decide)
  have h512 : 512 ∣ n.factorization 257 := by
    by_contra hn
    have E : n.factorization 257 = 256*(2*(n.factorization 257/512)+1) := by omega
    have P : Nat.Prime 25601 := by norm_num
    have Q := source 25601 256 _ P (by decide) E (by decide)
    exact no3 25601 P (by decide) (by decide) (by decide) Q (by decide)
  by_contra hn
  have E : n.factorization 257 = 512*(2*(n.factorization 257/1024)+1) := by omega
  have P : Nat.Prime 40961 := by norm_num
  have Q := source 40961 512 _ P (by decide) E (by
    change 40961 ∣ 257^(256*2)+1
    rw [pow_mul]
    decide)
  exact no3 40961 P (by decide) (by decide) (by decide) Q (by decide)


/-- Every candidate has 607 and exactly one of the two indicated ordinary prime divisors. -/
def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 →
    24 ≤ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → 19 ∣ n → 31 ∣ n →
    ¬ 37 ∣ n → ¬ 61 ∣ n → ¬ 127 ∣ n → ¬ 151 ∣ n → 223 ∣ n → ¬ 1783 ∣ n →
    1024 ∣ n.factorization 257 → 607 ∣ n ∧
      ((3967 ∣ n ∧ ¬ 4111 ∣ n) ∨ (4111 ∣ n ∧ ¬ 3967 ∣ n))

/-- Uniform binary-exponent bound on the 3967 branch at a fixed admissible exponent. -/
def H2 : Prop := ∀ e : ℕ, 1024 ∣ e → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 →
    24 ≤ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → 19 ∣ n → 31 ∣ n →
    ¬ 37 ∣ n → ¬ 61 ∣ n → ¬ 127 ∣ n → ¬ 151 ∣ n → 223 ∣ n → ¬ 1783 ∣ n →
    n.factorization 257 = e → 607 ∣ n → 3967 ∣ n → ¬ 4111 ∣ n → padicValNat 2 n ≤ A

/-- Uniform binary-exponent bound on the 4111 branch at a fixed admissible exponent. -/
def H3 : Prop := ∀ e : ℕ, 1024 ∣ e → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 →
    24 ≤ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → 19 ∣ n → 31 ∣ n →
    ¬ 37 ∣ n → ¬ 61 ∣ n → ¬ 127 ∣ n → ¬ 151 ∣ n → 223 ∣ n → ¬ 1783 ∣ n →
    n.factorization 257 = e → 607 ∣ n → 4111 ∣ n → ¬ 3967 ∣ n → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ e
  by_cases hd : 1024 ∣ e
  · obtain ⟨A, hA⟩ := h₂ e hd
    obtain ⟨B, hB⟩ := h₃ e hd
    refine ⟨max A B, ?_⟩
    intro n h hS he ha hlarge h3 h5 h7 h13 h19 h31 h37 h61 h127 h151 h223 h1783 hfixed
    obtain ⟨h607, cases⟩ := h₁ n h hS ha hlarge h3 h5 h7 h13 h19 h31 h37 h61 h127 h151 h223 h1783 (hfixed.symm ▸ hd)
    rcases cases with ⟨hl, hr⟩ | ⟨hr, hl⟩
    · exact (hA n h hS ha hlarge h3 h5 h7 h13 h19 h31 h37 h61 h127 h151 h223 h1783 hfixed h607 hl hr).trans (le_max_left _ _)
    · exact (hB n h hS ha hlarge h3 h5 h7 h13 h19 h31 h37 h61 h127 h151 h223 h1783 hfixed h607 hr hl).trans (le_max_right _ _)
  · refine ⟨0, ?_⟩
    intro n h hS he ha hlarge h3 h5 h7 h13 h19 h31 h37 h61 h127 h151 h223 h1783 hfixed
    exact (hd (hfixed ▸ exponent_dvd h hS he h5 h19)).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H2_R1_H2_R1
