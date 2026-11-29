import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
import Mathlib.NumberTheory.Multiplicity

/-! No overlap between an even component exponent and an inert prime of its unitary factor. -/
namespace RepeatedComponent
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (dvd_two_mul_of_src dvd_of_dvd_two_mul cop2 fact_pos)

private theorem layer_mod {b d : ℕ} (hb2 : b%2=1) (hb3 : b%3≠0)
    (hde : Even d) : (b^d+1)%12=2 := by
  obtain ⟨t,ht⟩ := hde
  rw [ht,←two_mul,pow_mul]
  have bm : b%12=1 ∨ b%12=5 ∨ b%12=7 ∨ b%12=11 := by omega
  have bs : b^2 ≡ 1 [MOD 12] := by
    change b^2%12=1
    rw [Nat.pow_mod]
    rcases bm with h|h|h|h <;> rw [h]
  have h := bs.pow t
  simp only [one_pow] at h
  change (b^2)^t % 12 = 1 at h
  omega

theorem no_overlap {b q e : ℕ} (hb2 : b%2=1) (hb3 : b%3≠0) (hq : q.Prime) (hq2 : q≠2) (hq3 : q%3=2)
    (he : e%2=0) (seed : q∣b^e+1)
    (unique : ∀ r, r.Prime → r≠2 → r%3=2 → r∣b^e+1 → r=q) :
    ¬q∣e := by
  rintro ⟨d,hd⟩
  have : Fact q.Prime := ⟨hq⟩
  have hodd := hq.odd_of_ne_two hq2
  have hde : Even d := by
    rw [hd,Nat.mul_mod,Nat.odd_iff.mp hodd] at he
    exact Nat.even_iff.mpr (by simpa using he)
  have qbase : q∣b^d+1 := by
    apply (ZMod.natCast_eq_zero_iff ..).mp
    have h := (ZMod.natCast_eq_zero_iff ..).mpr seed
    rw [hd,mul_comm q,pow_mul] at h
    push_cast at h ⊢
    simpa [ZMod.pow_card] using h
  have sub : b^d+1 ∣ b^e+1 := by
    rw [hd,mul_comm q,pow_mul]
    simpa using hodd.nat_add_dvd_pow_add_pow (b^d) 1
  obtain ⟨v,hv⟩ := sub
  have vpos : v≠0 := by rintro rfl; simp at hv
  have hmod := layer_mod hb2 hb3 (Nat.even_iff.mpr he)
  have hmod' := layer_mod hb2 hb3 hde
  rw [hv,Nat.mul_mod,hmod'] at hmod
  have v3 : v%3=1 := by omega
  have v2 : v%2=1 := by omega
  have hvfull : v∣b^e+1 := by rw [hv]; exact dvd_mul_left ..
  have hx : ¬q∣b^d := by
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

theorem unique_inert {n b q : ℕ} (hb : b.Prime) {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n)
    (hsim : ∀ r∈n.primeFactors, r≠2 → n.factorization r=1 → r%3≠2)
    (baseMem : b ∈ S) (card : S.card=2)
    (hq : q.Prime) (hq2 : q≠2) (hq3 : q%3=2) (hseed : q∣1+b^(n.factorization b)) :
    ∀ r, r.Prime → r≠2 → r%3=2 → r∣b^(n.factorization b)+1 → r=q := by
  have baseSq := ((hs b).mp baseMem).2.2
  have pos : 2 ≤ n.factorization b := (hb.pow_dvd_iff_le_factorization hn.2.ne').mp baseSq
  have baseFactor := Nat.mem_primeFactors.mpr ⟨hb, (dvd_pow_self b (by decide : 2≠0)).trans baseSq,hn.2.ne'⟩
  have mem {v : ℕ} (hp : v.Prime) (ne2 : v≠2) (hm3 : v%3=2) (hfull : v∣1+b^(n.factorization b)) : v ∈ S.erase b := by
    have neBase : v ≠ b := by
      intro hvb; subst v
      exact hb.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self b (by omega : n.factorization b≠0))).mp hfull)
    have hvn := dvd_of_dvd_two_mul (cop2 hp ne2) (dvd_two_mul_of_src hn baseFactor hfull)
    have hvm := Nat.mem_primeFactors.mpr ⟨hp,hvn,hn.2.ne'⟩
    have hpos := fact_pos hvm
    have hmul : 2 ≤ n.factorization v := by
      by_contra hlt
      exact hsim v hvm ne2 (by omega) hm3
    exact Finset.mem_erase.mpr ⟨neBase,(hs v).mpr ⟨hp,ne2,(hp.pow_dvd_iff_le_factorization hn.2.ne').mpr hmul⟩⟩
  intro r hr hr2 hr3 hd
  have card1 := Finset.card_erase_add_one baseMem
  exact Finset.card_le_one.mp (show (S.erase b).card ≤ 1 by omega) r
    (mem hr hr2 hr3 (by simpa [add_comm] using hd)) q (mem hq hq2 hq3 hseed)

theorem for_unitary {n b q : ℕ} (hb : b.Prime) (hb2 : b%2=1) (hb3 : b%3≠0) {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n)
    (hsim : ∀ r∈n.primeFactors, r≠2 → n.factorization r=1 → r%3≠2)
    (baseMem : b ∈ S) (card : S.card=2) (ev : n.factorization b % 2=0)
    (hq : q.Prime) (hq2 : q≠2) (hq3 : q%3=2) (hseed : q∣1+b^(n.factorization b)) :
    ¬ q ∣ n.factorization b := by
  apply no_overlap hb2 hb3 hq hq2 hq3 ev (by simpa [add_comm] using hseed)
  exact unique_inert hb hn hs hsim baseMem card hq hq2 hq3 hseed

/-- An odd layer congruent to one modulo three has even inert-prime support
with multiplicity. Under uniqueness a given inert prime occurs at least twice. -/
theorem square_inert {b e q : ℕ} (hb2 : b%2=1) (hb3 : b%3≠0) (he : e%2=0)
    (hq : q.Prime) (hq2 : q≠2) (hq3 : q%3=2) (seed : q∣b^e+1)
    (unique : ∀ r, r.Prime → r≠2 → r%3=2 → r∣b^e+1 → r=q) :
    q^2 ∣ b^e+1 := by
  have hm := layer_mod hb2 hb3 (Nat.even_iff.mpr he)
  let u := (b^e+1)/2
  have hu : b^e+1=2*u := by dsimp [u]; omega
  have hqu : q ∣ u := by
    rw [hu] at seed
    exact (hq.dvd_mul.mp seed).resolve_left (fun v => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp v))
  obtain ⟨t,ht⟩ := hqu
  have hum : u%3=1 := by dsimp [u]; omega
  have huo : u%2=1 := by dsimp [u]; omega
  have htm : (q%3*(t%3))%3=1 := by rw [←Nat.mul_mod,←ht,hum]
  rw [hq3] at htm
  obtain ⟨r,hr,hrt,hr3⟩ := exists_prime_mod3 t (by omega)
  have ru : r∣u := ht ▸ hrt.trans (dvd_mul_left ..)
  have r2 : r≠2 := by rintro rfl; omega
  have eq := unique r hr r2 hr3 (ru.trans (hu ▸ dvd_mul_left ..))
  subst r
  rw [hu,ht,pow_two]
  exact (Nat.mul_dvd_mul_left q hrt).trans (dvd_mul_left ..)

/-- If 5 divides an even-exponent unitary component at an odd prime different from 3,
the component prime is one of the two fourth roots of unity of order four modulo 25. -/
theorem reciprocal_five {n b : ℕ} {S : Finset ℕ} (hb : b.Prime) (hb3 : b ≠ 3)
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (hsim : ∀ r∈n.primeFactors, r≠2 → n.factorization r=1 → r%3≠2)
    (baseMem : b∈S) (card : S.card=2) (ev : n.factorization b%2=0)
    (seed : 5∣1+b^(n.factorization b)) :
    ¬5∣n.factorization b ∧ (b%25=7 ∨ b%25=18) := by
  let f := n.factorization b
  have hb2 := Nat.odd_iff.mp (hb.odd_of_ne_two ((hs b).mp baseMem).2.1)
  have hb3' : b%3 ≠ 0 := by
    intro h
    exact hb3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hb).mp (Nat.dvd_of_mod_eq_zero h)).symm
  have uq := unique_inert hb hn hs hsim baseMem card (by decide : Nat.Prime 5) (by decide) (by decide) seed
  have sd : 5∣b^f+1 := by simpa [f,add_comm] using seed
  have nf := no_overlap hb2 hb3' (by decide : Nat.Prime 5) (by decide) (by decide) ev sd uq
  refine ⟨nf,?_⟩
  have sq := square_inert hb2 hb3' ev (by decide : Nat.Prime 5) (by decide) (by decide) sd uq
  have fpos : f≠0 := by intro h; rw [h] at sd; norm_num at sd
  have cop : Nat.Coprime b 5 := by
    apply (Nat.coprime_primes hb (by decide)).mpr
    rintro rfl
    exact (by decide : ¬5∣1) ((Nat.dvd_add_right (dvd_pow_self 5 fpos)).mp sd)
  have period : b^20 ≡ 1 [MOD 25] := by
    have hv : Nat.totient 25=20 := by decide
    simpa [hv] using (Nat.ModEq.pow_totient (cop.pow_right 2))
  have red : b^f ≡ b^(f%20) [MOD 25] := by
    conv_lhs => rw [←Nat.mod_add_div f 20,pow_add,pow_mul]
    simpa using (Nat.ModEq.refl (b^(f%20))).mul (period.pow (f/20))
  have val : (b%25)^(f%20)%25 = 24 := by
    have ss : (b^f+1)%25=0 := Nat.mod_eq_zero_of_dvd sq
    change b^f%25 = b^(f%20)%25 at red
    rw [←Nat.pow_mod]
    omega
  have finiteCheck : ∀ x : Fin 25, ∀ k : Fin 20, k.val%2=0 → k.val%5≠0 →
      x.val^k.val%25=24 → x.val=7 ∨ x.val=18 := by decide
  exact finiteCheck ⟨b%25,Nat.mod_lt _ (by decide)⟩ ⟨f%20,Nat.mod_lt _ (by decide)⟩ (by dsimp [f] at *; omega)
    (by change f%20%5≠0; dsimp [f]; omega) val

end RepeatedComponent

#print axioms RepeatedComponent.reciprocal_five
#print axioms RepeatedComponent.for_unitary

