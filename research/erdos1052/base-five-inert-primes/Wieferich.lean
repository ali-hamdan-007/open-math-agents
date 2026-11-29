import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

/- The base-5 argument was outlined by @billylubanski in upstream PR 66348.
The order calculation follows the base-2 SimpleThreeLayers.wieferich proof. -/
namespace FiveComponent
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (dvd_two_mul_of_src dvd_of_dvd_two_mul cop2 fact_pos)

theorem wieferich {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n)
    (hsim : ∀ r∈n.primeFactors, r≠2 → n.factorization r=1 → r%3≠2)
    (five : 5 ∈ S) (card : S.card=2) (ev : n.factorization 5 % 2=0)
    (hq : q.Prime) (hq2 : q≠2) (hq3 : q%3=2) (hseed : q∣1+5^(n.factorization 5)) :
    5^(q-1) ≡ 1 [MOD q^2] := by
  have fiveP : Nat.Prime 5 := by decide
  have fivesq := ((hs 5).mp five).2.2
  have pos : 2 ≤ n.factorization 5 := (fiveP.pow_dvd_iff_le_factorization hn.2.ne').mp fivesq
  have fivemem := Nat.mem_primeFactors.mpr ⟨fiveP, (dvd_pow_self 5 (by decide : 2≠0)).trans fivesq,hn.2.ne'⟩
  obtain ⟨k,d,hqd,hed⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n.factorization 5 ≠ 0) q hq.ne_one
  have hodd : Odd (q^k) := (hq.odd_of_ne_two hq2).pow
  have hdp : d ≠ 0 := by intro h; simp [h] at hed; omega
  have hde : Even d := by
    rw [hed, Nat.mul_mod, Nat.odd_iff.mp hodd] at ev
    exact Nat.even_iff.mpr (by simpa using ev)
  have hsub : 5^d+1 ∣ 1+5^(n.factorization 5) := by
    rw [hed,mul_comm (q^k),pow_mul,add_comm 1]
    simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow (5^d) 1 hodd
  haveI : Fact q.Prime := ⟨hq⟩
  have hqdv : q∣5^d+1 := by
    apply (ZMod.natCast_eq_zero_iff ..).mp
    have h := (ZMod.natCast_eq_zero_iff ..).mpr hseed
    rw [hed, mul_comm (q^k), pow_mul] at h
    push_cast at h ⊢
    simpa [add_comm] using h
  have hm : (5^d+1)%12=2 := by
    obtain ⟨t,ht⟩ := hde
    rw [ht,←two_mul,pow_mul]
    have h := (show 5^2 ≡ 1 [MOD 12] by decide).pow t
    simp only [one_pow] at h
    change (5^2)^t % 12 = 1 at h
    omega
  let u := (5^d+1)/2
  have hu : 5^d+1=2*u := by dsimp [u]; omega
  have hum : u%3=1 := by dsimp [u]; omega
  have huo : u%2=1 := by dsimp [u]; omega
  have hqu : q ∣ u := by
    rw [hu] at hqdv
    exact (hq.dvd_mul.mp hqdv).resolve_left (fun v => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp v))
  obtain ⟨t,ht⟩ := hqu
  have htm : (q%3*(t%3))%3=1 := by rw [←Nat.mul_mod,←ht,hum]
  rw [hq3] at htm
  obtain ⟨r,hr,hrt,hr3⟩ := exists_prime_mod3 t (by omega)
  have mem {v : ℕ} (hp : v.Prime) (hm3 : v%3=2) (hv : v∣u) : v ∈ S.erase 5 := by
    have hfull := hv.trans ((show u ∣ 5^d+1 by rw [hu]; exact dvd_mul_left ..).trans hsub)
    have ne2 : v ≠ 2 := by rintro rfl; omega
    have ne5 : v ≠ 5 := by
      rintro rfl
      exact (by decide : ¬5∣1) ((Nat.dvd_add_left (dvd_pow_self 5 (by omega : n.factorization 5≠0))).mp hfull)
    have hvn := dvd_of_dvd_two_mul (cop2 hp ne2) (dvd_two_mul_of_src hn fivemem hfull)
    have hvm := Nat.mem_primeFactors.mpr ⟨hp,hvn,hn.2.ne'⟩
    have hpos := fact_pos hvm
    have hmul : 2 ≤ n.factorization v := by
      by_contra hlt
      exact hsim v hvm ne2 (by omega) hm3
    exact Finset.mem_erase.mpr ⟨ne5,(hs v).mpr ⟨hp,ne2,(hp.pow_dvd_iff_le_factorization hn.2.ne').mpr hmul⟩⟩
  have card1 := Finset.card_erase_add_one five
  have eq := Finset.card_le_one.mp (show (S.erase 5).card ≤ 1 by omega) r
    (mem hr hr3 (ht ▸ hrt.trans (dvd_mul_left ..))) q
    (mem hq hq3 (ht ▸ dvd_mul_right ..))
  subst r
  have sq : q^2 ∣ 5^d+1 := by
    rw [hu,ht,pow_two]
    exact (Nat.mul_dvd_mul_left q hrt).trans (dvd_mul_left ..)
  have q5 : q ≠ 5 := by
    rintro rfl
    exact (by decide : ¬5∣1) ((Nat.dvd_add_left (dvd_pow_self 5 (by omega : n.factorization 5≠0))).mp hseed)
  let b := (5 : ZMod (q^2))
  have he := (ZMod.natCast_eq_zero_iff _ _).mpr sq
  push_cast at he
  have hb : b^d = -1 := by dsimp [b]; exact eq_neg_of_add_eq_zero_left he
  have ho : orderOf b ∣ 2*d := orderOf_dvd_of_pow_eq_one (by rw [mul_comm,pow_mul,hb]; norm_num)
  have hcp : Nat.Coprime q (2*d) := hq.coprime_iff_not_dvd.mpr fun dv =>
    ((hq.dvd_mul.mp dv).elim (fun H => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp H)) hqd)
  have hc : Nat.Coprime (orderOf b) q := (hcp.coprime_dvd_right ho).symm
  have cp := (Nat.coprime_primes fiveP hq).mpr q5.symm
  have hp := Nat.ModEq.pow_totient (cp.pow_right 2)
  have htot : b^(Nat.totient (q^2)) = 1 := by
    simpa [b] using (ZMod.natCast_eq_natCast_iff ..).mpr hp
  rw [Nat.totient_prime_pow_succ hq 1,pow_one] at htot
  have hd := hc.dvd_of_dvd_mul_left (orderOf_dvd_of_pow_eq_one htot)
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  simpa [b] using (orderOf_dvd_iff_pow_eq_one.mp hd)
end FiveComponent
