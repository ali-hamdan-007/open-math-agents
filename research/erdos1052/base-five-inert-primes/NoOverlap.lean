import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
import Mathlib.NumberTheory.Multiplicity

namespace FiveNoOverlap
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (dvd_two_mul_of_src dvd_of_dvd_two_mul cop2 fact_pos)

private theorem layer_mod {d : ℕ} (hde : Even d) : (5^d+1)%12=2 := by
  obtain ⟨t,ht⟩ := hde
  rw [ht,←two_mul,pow_mul]
  have h := (show 5^2 ≡ 1 [MOD 12] by decide).pow t
  simp only [one_pow] at h
  change (5^2)^t % 12 = 1 at h
  omega

theorem no_overlap {q e : ℕ} (hq : q.Prime) (hq2 : q≠2) (hq3 : q%3=2)
    (he : e%2=0) (seed : q∣5^e+1)
    (unique : ∀ r, r.Prime → r≠2 → r%3=2 → r∣5^e+1 → r=q) :
    ¬q∣e := by
  rintro ⟨d,hd⟩
  haveI : Fact q.Prime := ⟨hq⟩
  have hodd := hq.odd_of_ne_two hq2
  have hde : Even d := by
    rw [hd,Nat.mul_mod,Nat.odd_iff.mp hodd] at he
    exact Nat.even_iff.mpr (by simpa using he)
  have qbase : q∣5^d+1 := by
    apply (ZMod.natCast_eq_zero_iff ..).mp
    have h := (ZMod.natCast_eq_zero_iff ..).mpr seed
    rw [hd,mul_comm q,pow_mul] at h
    push_cast at h ⊢
    simpa [ZMod.pow_card] using h
  have sub : 5^d+1 ∣ 5^e+1 := by
    rw [hd,mul_comm q,pow_mul]
    simpa using hodd.nat_add_dvd_pow_add_pow (5^d) 1
  obtain ⟨v,hv⟩ := sub
  have vpos : v≠0 := by rintro rfl; simp at hv
  have hmod := layer_mod (Nat.even_iff.mpr he)
  have hmod' := layer_mod hde
  rw [hv,Nat.mul_mod,hmod'] at hmod
  have v3 : v%3=1 := by omega
  have v2 : v%2=1 := by omega
  have hvfull : v∣5^e+1 := by rw [hv]; exact dvd_mul_left ..
  have hx : ¬q∣5^d := by
    intro h
    exact hq.not_dvd_one ((Nat.dvd_add_right h).mp qbase)
  have lte := padicValNat.pow_add_pow hodd qbase hx hodd
  rw [one_pow,←pow_mul,mul_comm d q,←hd,padicValNat_self,hv,padicValNat.mul (by positivity) vpos] at lte
  have val : padicValNat q v = 1 := by omega
  have qv : q ∣ v := (dvd_iff_padicValNat_ne_zero vpos).mpr (by omega)
  obtain ⟨t,ht⟩ := qv
  have htm : (q%3*(t%3))%3=1 := by rw [←Nat.mul_mod,←ht,v3]
  rw [hq3] at htm
  obtain ⟨r,hr,hrt,hr3⟩ := exists_prime_mod3 t (by omega)
  have rv : r∣v := ht ▸ hrt.trans (dvd_mul_left ..)
  have r2 : r≠2 := by rintro rfl; omega
  have eq := unique r hr r2 hr3 (rv.trans hvfull)
  subst r
  have sq : q^2∣v := by rw [ht,pow_two]; exact Nat.mul_dvd_mul_left q hrt
  have := (padicValNat_dvd_iff_le vpos).mp sq
  omega

theorem for_unitary {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n)
    (hsim : ∀ r∈n.primeFactors, r≠2 → n.factorization r=1 → r%3≠2)
    (five : 5 ∈ S) (card : S.card=2) (ev : n.factorization 5 % 2=0)
    (hq : q.Prime) (hq2 : q≠2) (hq3 : q%3=2) (hseed : q∣1+5^(n.factorization 5)) :
    ¬ q ∣ n.factorization 5 := by
  have fiveP : Nat.Prime 5 := by decide
  have fivesq := ((hs 5).mp five).2.2
  have pos : 2 ≤ n.factorization 5 := (fiveP.pow_dvd_iff_le_factorization hn.2.ne').mp fivesq
  have fivemem := Nat.mem_primeFactors.mpr ⟨fiveP, (dvd_pow_self 5 (by decide : 2≠0)).trans fivesq,hn.2.ne'⟩
  have mem {v : ℕ} (hp : v.Prime) (ne2 : v≠2) (hm3 : v%3=2) (hfull : v∣1+5^(n.factorization 5)) : v ∈ S.erase 5 := by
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
  apply no_overlap hq hq2 hq3 ev (by simpa [add_comm] using hseed)
  intro r hr hr2 hr3 hd
  have card1 := Finset.card_erase_add_one five
  exact Finset.card_le_one.mp (show (S.erase 5).card ≤ 1 by omega) r
    (mem hr hr2 hr3 (by simpa [add_comm] using hd)) q (mem hq hq2 hq3 hseed)
end FiveNoOverlap
