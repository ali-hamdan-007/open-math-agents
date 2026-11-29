import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

namespace Erdos1052.ChainRoots

open Finset

private theorem prime_dvd_mul_list {p a b c : ℕ} (hp : p.Prime)
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (h : p ∣ a * b * c) :
    p = a ∨ p = b ∨ p = c := by
  simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp ha,
    Nat.prime_dvd_prime_iff_eq hp hb, Nat.prime_dvd_prime_iff_eq hp hc] at h
  tauto

theorem order_61 : orderOf (2 : ZMod 61) = 60 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · reduce_mod_char
  · intro p hp hd
    have e : p = 2 ∨ p = 3 ∨ p = 5 := by
      have h : p ∣ 4 * 3 * 5 := hd
      rcases hp.dvd_mul.mp h with h | h
      · rcases hp.dvd_mul.mp h with h | h
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp
            (hp.dvd_of_dvd_pow (n := 2) (m := 2) h))
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h))
    rcases e with rfl | rfl | rfl
    all_goals
      norm_num1
      reduce_mod_char
      decide

theorem order_16381 : orderOf (2 : ZMod 16381) = 16380 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · reduce_mod_char
  · intro p hp hd
    have e : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 13 := by
      have h : p ∣ (2 ^ 2 * 3 ^ 2) * (5 * 7 * 13) := hd
      rcases hp.dvd_mul.mp h with h | h
      · rcases hp.dvd_mul.mp h with h | h
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow h))
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow h)))
      · exact Or.inr (Or.inr (prime_dvd_mul_list hp (by decide) (by decide) (by decide) h))
    rcases e with rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num1
      reduce_mod_char
      decide

theorem order_1048573 : orderOf (2 : ZMod 1048573) = 1048572 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · reduce_mod_char
  · intro p hp hd
    have e : p = 2 ∨ p = 3 ∨ p = 7 ∨ p = 19 ∨ p = 73 := by
      have h : p ∣ (2 ^ 2 * 3 ^ 3) * (7 * 19 * 73) := hd
      rcases hp.dvd_mul.mp h with h | h
      · rcases hp.dvd_mul.mp h with h | h
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow h))
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow h)))
      · exact Or.inr (Or.inr (prime_dvd_mul_list hp (by decide) (by decide) (by decide) h))
    rcases e with rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num1
      reduce_mod_char
      decide

private theorem residue_of_seed {r a d : ℕ}
    (hdpos : 0 < d) (ho : orderOf (2 : ZMod r) = 2 * d)
    (hd : (2 : ZMod r) ^ d = -1) (hseed : r ∣ 2 ^ a + 1) :
    a % (2 * d) = d % (2 * d) := by
  have hcast := (ZMod.natCast_eq_zero_iff _ _).mpr hseed
  push_cast at hcast
  have hpow : (2 : ZMod r) ^ a = -1 := eq_neg_of_add_eq_zero_left hcast
  have hfinite : IsOfFinOrder (2 : ZMod r) := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨2 * d, by omega, ho ▸ pow_orderOf_eq_one (2 : ZMod r)⟩
  have e := hfinite.pow_inj_mod.mp (hpow.trans hd.symm)
  simpa only [ho] using e

theorem seed_residue_61 {a : ℕ} (hseed : 61 ∣ 2 ^ a + 1) : a % 60 = 30 :=
  residue_of_seed (d := 30) (by decide) order_61 (by reduce_mod_char) hseed

theorem seed_residue_16381 {a : ℕ} (hseed : 16381 ∣ 2 ^ a + 1) : a % 16380 = 8190 :=
  residue_of_seed (d := 8190) (by decide) order_16381 (by reduce_mod_char) hseed

theorem seed_residue_1048573 {a : ℕ} (hseed : 1048573 ∣ 2 ^ a + 1) :
    a % 1048572 = 524286 :=
  residue_of_seed (d := 524286) (by decide) order_1048573 (by reduce_mod_char) hseed

/-- A residue class for the seed exponent supplies the entire corresponding smaller seed. -/
theorem smaller_seed_dvd {a d : ℕ} (ha : a % (2 * d) = d) :
    2 ^ d + 1 ∣ 2 ^ a + 1 := by
  have e := Nat.mod_add_div a (2*d)
  rw [ha] at e
  have eq : a = d * (2 * (a / (2*d)) + 1) := by
    simpa only [mul_add, mul_one, ← mul_assoc, mul_comm d 2, add_comm] using e.symm
  have odd : Odd (2 * (a / (2*d)) + 1) := ⟨a / (2*d), rfl⟩
  conv_rhs => rw [eq, pow_mul]
  simpa using odd.nat_add_dvd_pow_add_pow (2 ^ d) 1

theorem seed_30_dvd {a : ℕ} (ha : 61 ∣ 2 ^ a + 1 ∨ 16381 ∣ 2 ^ a + 1) :
    2 ^ 30 + 1 ∣ 2 ^ a + 1 := by
  apply smaller_seed_dvd (d := 30)
  rcases ha with h | h
  · exact seed_residue_61 h
  · have eq := seed_residue_16381 h
    omega

theorem seed_14_dvd {a : ℕ} (ha : 1048573 ∣ 2 ^ a + 1) :
    2 ^ 14 + 1 ∣ 2 ^ a + 1 := by
  apply smaller_seed_dvd (d := 14)
  have eq := seed_residue_1048573 ha
  omega

theorem seed_78_dvd {a : ℕ} (ha : 16381 ∣ 2 ^ a + 1) :
    2 ^ 78 + 1 ∣ 2 ^ a + 1 := by
  apply smaller_seed_dvd (d := 78)
  have eq := seed_residue_16381 ha
  omega

end Erdos1052.ChainRoots

#print axioms Erdos1052.ChainRoots.seed_30_dvd
#print axioms Erdos1052.ChainRoots.seed_14_dvd
#print axioms Erdos1052.ChainRoots.seed_78_dvd
