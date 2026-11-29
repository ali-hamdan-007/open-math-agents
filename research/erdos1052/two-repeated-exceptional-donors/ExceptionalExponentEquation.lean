import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import ExceptionalPrimes
import Mathlib.NumberTheory.Fermat
import Mathlib.Tactic.ReduceModChar

/-! The exceptional Fermat factor and its repeated-prime donor obstruction. -/

namespace Erdos1052ExceptionalExponent

open Erdos1052ExceptionalPrimes

def Equation (n : ℕ) := (∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n ∧ 0 < n

private theorem component {n p q : ℕ} (h : Equation n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ p ^ n.factorization p + 1) : q ∣ n := by
  have hm := Nat.mem_primeFactors.mpr ⟨hp, hpn, h.2.ne'⟩
  have H := hd.trans (Finset.dvd_prod_of_mem (fun r => r ^ n.factorization r + 1) hm)
  rw [show (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n by
    simpa only [add_comm] using h.1] at H
  exact (hq.dvd_mul.mp H).resolve_left fun hc => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hc)

private theorem simple_step {n w p q : ℕ} (h : Equation n)
    (hS : ∀ r, r ∈ ({167772161,w} : Finset ℕ) ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n) (hpz : p ≠ 167772161) (hpw : p ≠ w)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ p+1) : q ∣ n := by
  have hpos := hp.factorization_pos_of_dvd h.2.ne' hpn
  have hn : ¬ 2 ≤ n.factorization p := by
    intro hv
    have hm := (hS p).mpr ⟨hp,hp2,(hp.pow_dvd_iff_le_factorization h.2.ne').mpr hv⟩
    simp [hpz,hpw] at hm
  have he : n.factorization p = 1 := by omega
  exact component h hp hpn hq hq2 (by rwa [he, pow_one])

private theorem odd_root {p z d k : ℕ} (hk : Odd k) (hd : p ∣ z^d+1) : p ∣ z^(d*k)+1 := by
  have hm := hk.nat_add_dvd_pow_add_pow (z^d) 1
  rw [one_pow, ← pow_mul] at hm
  exact hd.trans hm

private theorem root_mod {q d : ℕ} (h : (167772161 : ZMod q)^d+1=0) : q ∣ 167772161^d+1 := by
  apply (ZMod.natCast_eq_zero_iff ..).mp
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] using h
/-- The large repeated exponent is divisible by 16384 throughout the exceptional branch. -/
theorem exponent_dvd {n w : ℕ} (h : Equation n)
    (hS : ∀ r, r ∈ ({167772161,w} : Finset ℕ) ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n)
    (hwmax : w ≤ 25085) (he : Even (n.factorization 167772161))
    (hsmall : ∀ q, q.Prime → q ∣ n → q < 2100 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) :
    16384 ∣ n.factorization 167772161 := by
  have hzn2 := ((hS 167772161).mp (by simp)).2.2
  have hzn : 167772161 ∣ n := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hzn2
  have hepos := prime_167772161.factorization_pos_of_dvd h.2.ne' hzn
  obtain ⟨s,k,hk,hval⟩ := Nat.exists_eq_two_pow_mul_odd hepos.ne'
  have hsmin : 1 ≤ s := by
    by_contra! hf
    have hs : s = 0 := by omega
    simp [hs] at hval
    exact (Nat.not_even_iff_odd.mpr hk) (hval ▸ he)
  by_cases hb : 14 ≤ s
  · rw [hval]
    exact (show (2:ℕ)^14 ∣ 2^s from pow_dvd_pow 2 hb).trans (dvd_mul_right _ _)
  exfalso
  have root : ∀ q, q.Prime → q ≠ 2 → q ∣ 167772161^(2^s)+1 → q ∣ n := by
    intro q hq hq2 hd
    apply component h prime_167772161 hzn hq hq2
    rw [hval]
    exact odd_root hk hd
  have hc : s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨ s=10 ∨ s=11 ∨ s=12 ∨ s=13 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h0 := root 14073749003304961 prime_14073749003304961 (by decide) (root_mod (by reduce_mod_char))
    have h1 := simple_step h hS prime_14073749003304961 (by decide) h0 (by decide) (ne_of_gt (lt_of_le_of_lt hwmax (by decide))) prime_7036874501652481 (by decide) (by decide)
    have h2 := simple_step h hS prime_7036874501652481 (by decide) h1 (by decide) (ne_of_gt (lt_of_le_of_lt hwmax (by decide))) prime_911 (by decide) (by decide)
    have H := hsmall 911 prime_911 h2 (by decide)
    exact (by decide : ¬ (911 = 2 ∨ 911 = 3 ∨ 911 = 5 ∨ 911 = 7 ∨ 911 = 19 ∨ 911 = 31 ∨ 911 = 223 ∨ 911 = 607)) H
  · have h0 := root 41 prime_41 (by decide) (root_mod (by reduce_mod_char))
    have H := hsmall 41 prime_41 h0 (by decide)
    exact (by decide : ¬ (41 = 2 ∨ 41 = 3 ∨ 41 = 5 ∨ 41 = 7 ∨ 41 = 19 ∨ 41 = 31 ∨ 41 = 223 ∨ 41 = 607)) H
  · have h0 := root 17 prime_17 (by decide) (root_mod (by reduce_mod_char))
    have H := hsmall 17 prime_17 h0 (by decide)
    exact (by decide : ¬ (17 = 2 ∨ 17 = 3 ∨ 17 = 5 ∨ 17 = 7 ∨ 17 = 19 ∨ 17 = 31 ∨ 17 = 223 ∨ 17 = 607)) H
  · have h0 := root 1601 prime_1601 (by decide) (root_mod (by reduce_mod_char))
    have H := hsmall 1601 prime_1601 h0 (by decide)
    exact (by decide : ¬ (1601 = 2 ∨ 1601 = 3 ∨ 1601 = 5 ∨ 1601 = 7 ∨ 1601 = 19 ∨ 1601 = 31 ∨ 1601 = 223 ∨ 1601 = 607)) H
  · have h0 := root 8985217 prime_8985217 (by decide) (root_mod (by reduce_mod_char))
    have h1 := simple_step h hS prime_8985217 (by decide) h0 (by decide) (ne_of_gt (lt_of_le_of_lt hwmax (by decide))) prime_11 (by decide) (by decide)
    have H := hsmall 11 prime_11 h1 (by decide)
    exact (by decide : ¬ (11 = 2 ∨ 11 = 3 ∨ 11 = 5 ∨ 11 = 7 ∨ 11 = 19 ∨ 11 = 31 ∨ 11 = 223 ∨ 11 = 607)) H
  · have h0 := root 257 prime_257 (by decide) (root_mod (by reduce_mod_char))
    have H := hsmall 257 prime_257 h0 (by decide)
    exact (by decide : ¬ (257 = 2 ∨ 257 = 3 ∨ 257 = 5 ∨ 257 = 7 ∨ 257 = 19 ∨ 257 = 31 ∨ 257 = 223 ∨ 257 = 607)) H
  · have h0 := root 1598335132922881 prime_1598335132922881 (by decide) (root_mod (by reduce_mod_char))
    have h1 := simple_step h hS prime_1598335132922881 (by decide) h0 (by decide) (ne_of_gt (lt_of_le_of_lt hwmax (by decide))) prime_17 (by decide) (by decide)
    have H := hsmall 17 prime_17 h1 (by decide)
    exact (by decide : ¬ (17 = 2 ∨ 17 = 3 ∨ 17 = 5 ∨ 17 = 7 ∨ 17 = 19 ∨ 17 = 31 ∨ 17 = 223 ∨ 17 = 607)) H
  · have h0 := root 26113 prime_26113 (by decide) (root_mod (by reduce_mod_char))
    have h1 := simple_step h hS prime_26113 (by decide) h0 (by decide) (ne_of_gt (lt_of_le_of_lt hwmax (by decide))) prime_11 (by decide) (by decide)
    have H := hsmall 11 prime_11 h1 (by decide)
    exact (by decide : ¬ (11 = 2 ∨ 11 = 3 ∨ 11 = 5 ∨ 11 = 7 ∨ 11 = 19 ∨ 11 = 31 ∨ 11 = 223 ∨ 11 = 607)) H
  · have h0 := root 187438081 prime_187438081 (by decide) (root_mod (by reduce_mod_char))
    have h1 := simple_step h hS prime_187438081 (by decide) h0 (by decide) (ne_of_gt (lt_of_le_of_lt hwmax (by decide))) prime_13 (by decide) (by decide)
    have H := hsmall 13 prime_13 h1 (by decide)
    exact (by decide : ¬ (13 = 2 ∨ 13 = 3 ∨ 13 = 5 ∨ 13 = 7 ∨ 13 = 19 ∨ 13 = 31 ∨ 13 = 223 ∨ 13 = 607)) H
  · have h0 := root 59393 prime_59393 (by decide) (root_mod (by reduce_mod_char))
    have h1 := simple_step h hS prime_59393 (by decide) h0 (by decide) (ne_of_gt (lt_of_le_of_lt hwmax (by decide))) prime_521 (by decide) (by decide)
    have H := hsmall 521 prime_521 h1 (by decide)
    exact (by decide : ¬ (521 = 2 ∨ 521 = 3 ∨ 521 = 5 ∨ 521 = 7 ∨ 521 = 19 ∨ 521 = 31 ∨ 521 = 223 ∨ 521 = 607)) H
  · have h0 := root 2709200437249 prime_2709200437249 (by decide) (root_mod (by reduce_mod_char))
    have h1 := simple_step h hS prime_2709200437249 (by decide) h0 (by decide) (ne_of_gt (lt_of_le_of_lt hwmax (by decide))) prime_151 (by decide) (by decide)
    have H := hsmall 151 prime_151 h1 (by decide)
    exact (by decide : ¬ (151 = 2 ∨ 151 = 3 ∨ 151 = 5 ∨ 151 = 7 ∨ 151 = 19 ∨ 151 = 31 ∨ 151 = 223 ∨ 151 = 607)) H
  · have h0 := root 167116801 prime_167116801 (by decide) (root_mod (by reduce_mod_char))
    have h1 := simple_step h hS prime_167116801 (by decide) h0 (by decide) (ne_of_gt (lt_of_le_of_lt hwmax (by decide))) prime_431 (by decide) (by decide)
    have H := hsmall 431 prime_431 h1 (by decide)
    exact (by decide : ¬ (431 = 2 ∨ 431 = 3 ∨ 431 = 5 ∨ 431 = 7 ∨ 431 = 19 ∨ 431 = 31 ∨ 431 = 223 ∨ 431 = 607)) H
  · have h0 := root 2317762561 prime_2317762561 (by decide) (root_mod (by reduce_mod_char))
    have h1 := simple_step h hS prime_2317762561 (by decide) h0 (by decide) (ne_of_gt (lt_of_le_of_lt hwmax (by decide))) prime_74897 (by decide) (by decide)
    have h2 := simple_step h hS prime_74897 (by decide) h1 (by decide) (ne_of_gt (lt_of_le_of_lt hwmax (by decide))) prime_73 (by decide) (by decide)
    have H := hsmall 73 prime_73 h2 (by decide)
    exact (by decide : ¬ (73 = 2 ∨ 73 = 3 ∨ 73 = 5 ∨ 73 = 7 ∨ 73 = 19 ∨ 73 = 31 ∨ 73 = 223 ∨ 73 = 607)) H

#print axioms exponent_dvd

end Erdos1052ExceptionalExponent
