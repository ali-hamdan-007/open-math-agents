import OMAReductions.R_Erdos1052_erdos_1052_R1

open scoped BigOperators

namespace Erdos1052H3Research

open OMA.R_Erdos1052_erdos_1052_R1

theorem odd_prime_dvd_of_dvd_successor {n p q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ n.primeFactors)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ 1 + p ^ n.factorization p) : q ∣ n := by
  have hyp := hd.trans (Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hp)
  rw [prod_eq_two_mul h] at hyp
  rcases (Nat.Prime.dvd_mul hq).mp hyp with h2 | hn
  · exact False.elim (hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2))
  · exact hn

/-- The progression ν₂(n)=3328(2t+1) is incompatible with repeated-prime
kernel `{6007, 13313}` in the thick Erdős 1052 branch. -/
theorem obstruction_39937 {n t : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hkernel : S = {6007, 13313})
    (ha : padicValNat 2 n = 3328 * (2 * t + 1))
    (h1051 : ¬ 1051 ∣ n) : False := by
  have hn0 : n ≠ 0 := h.2.ne'
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  have h2mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn0⟩
  have hs : 39937 ∣ (2 : ℕ) ^ padicValNat 2 n + 1 := by
    rw [ha, pow_mul]
    have hz : 39937 ∣ ((2 : ℕ) ^ 64) ^ 52 + 1 := by decide
    rw [← pow_mul] at hz
    have ho : Odd (2 * t + 1) := ⟨t, rfl⟩
    have hm := ho.nat_add_dvd_pow_add_pow ((2 : ℕ) ^ 3328) 1
    rw [one_pow] at hm
    exact hz.trans hm
  have hp : Nat.Prime 39937 := by norm_num
  have hpn : 39937 ∣ n :=
    odd_prime_dvd_of_dvd_successor h h2mem hp (by decide)
      (by simpa only [Nat.factorization_def n Nat.prime_two, Nat.add_comm] using hs)
  have hpmem := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩
  have hpos := hp.factorization_pos_of_dvd hn0 hpn
  have hnotsq : ¬ 39937 ^ 2 ∣ n := by
    intro ht
    have hin := (hS 39937).mpr ⟨hp, by decide, ht⟩
    rw [hkernel] at hin
    exact (by decide : 39937 ∉ ({6007, 13313} : Finset ℕ)) hin
  have hpval : n.factorization 39937 = 1 := by
    have ht : ¬ 2 ≤ n.factorization 39937 :=
      fun he => hnotsq ((hp.pow_dvd_iff_le_factorization hn0).mpr he)
    omega
  apply h1051
  apply odd_prime_dvd_of_dvd_successor h hpmem (by norm_num) (by decide)
  rw [hpval]
  norm_num

end Erdos1052H3Research
