import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3_H1_R1

/-! Infinite index exclusions for the paired-source Fermat predecessor. -/

namespace FermatPredecessorIndex

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)

/-- A divisor of the index lifts a fixed divisor into the binary source. -/
theorem source_of_index_dvd {a k j d q : ℕ} (shape : a+1=2^k) (odd : Odd a)
    (period : (2:ℕ)^j ≡ 1 [MOD d]) (qd : q ∣ 2^d+1) (jk : j∣k) : q∣2^a+1 := by
  obtain ⟨t,rfl⟩ := jk
  have hh := period.pow t
  rw [←pow_mul,one_pow,←shape] at hh
  have da : d∣a := Nat.modEq_zero_iff_dvd.mp (hh.add_right_cancel' 1)
  obtain ⟨u,hu⟩ := da
  have ou : Odd u := by
    rw [hu] at odd
    exact (Nat.odd_mul.mp odd).2
  apply qd.trans
  rw [hu,pow_mul]
  simpa using ou.nat_add_dvd_pow_add_pow (2^d) 1

/-- The normalized identity permits at most seven contributions at three from simple successors. -/
theorem normalized_budget {a : ℕ} {Q : Finset ℕ}
    (valid : ∀ p∈Q,p.Prime ∧ p≠2 ∧ p≠3) (odd : Odd a)
    (E : (2^a+1)*8192*(∏p∈Q,(p+1))=2^(a+1)*6561*(∏p∈Q,p)) :
    (∑p∈Q,(p+1).factorization 3)≤7 := by
  have seed : 3∣2^a+1 := by simpa using odd.nat_add_dvd_pow_add_pow 2 1
  have hd : 3 * (∏q∈Q,(q+1)) ∣ 2^(a+1)*6561*(∏q∈Q,q) := by
    rw [← E]
    exact mul_dvd_mul (seed.trans (dvd_mul_right _ _)) (dvd_refl _)
  have nz (q : ℕ) (hq : q∈Q) : q≠0 := (valid q hq).1.ne_zero
  have pos (q : ℕ) (_ : q∈Q) : q+1≠0 := by omega
  have right := prod_ne_zero_iff.mpr nz
  have left := prod_ne_zero_iff.mpr pos
  have v := (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero (by decide : 3≠0) left)
    (Nat.mul_ne_zero (by positivity) right)).mpr hd 3
  have q0 (q : ℕ) (h : q∈Q) : q.factorization 3=0 :=
    Nat.factorization_eq_zero_of_not_dvd fun d => (valid q h).2.2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (valid q h).1).mp d).symm
  have v2 : (2^(a+1)).factorization 3=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun d => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow d))
  rw [Nat.factorization_mul (by decide) left, Finsupp.add_apply,
    show Nat.factorization 3 3=1 by decide +kernel,
    Nat.factorization_prod_apply pos, Nat.factorization_mul (by positivity) right, Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply,
    Nat.factorization_prod_apply nz,v2, show Nat.factorization 6561 3=8 by decide +kernel,
    sum_eq_zero q0] at v
  omega

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
/-- A paired source cannot occur at an index divisible by 113. -/
theorem not_113_of_pair {k a z w : ℕ} {Q : Finset ℕ} (shape : a+1=2^k) (odd : Odd a)
    (valid : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) (five : 5∈Q) (eleven : 11∈Q)
    (E : (2^a+1)*8192*(∏p∈Q,(p+1))=2^(a+1)*6561*(∏p∈Q,p))
    (zp : z.Prime) (wp : w.Prime) (zw : z≠w)
    (zs : z∣2^a+1) (ws : w∣2^a+1) (zc : 3∣z+1) (wc : 3∣w+1)
    (zb : 2^55≤z) (wb : 2^55≤w) : ¬113∣k := by
  intro bad
  have src : 20347∣2^a+1 := source_of_index_dvd (d:=3391) shape odd
    (by decide +kernel) (by decide +kernel) bad
  have bk := prime_dvd_prime_pow (e:=8) Nat.prime_three
  change ∀p : ℕ,p.Prime → p∣6561 → p∈({3}:Finset ℕ) at bk
  obtain ⟨child,source,_⟩ := facts (fun p hp => ⟨(valid p hp).1,(valid p hp).2.1⟩) bk E
  have hq := source 20347 (by norm_num) (by decide) (by decide) src
  have h5087 := child 5087 (by norm_num) (by decide) (by decide) 20347 hq (by decide)
  have h53 := child 53 (by decide) (by decide) (by decide) 5087 h5087 (by decide)
  have zm : z∈Q := source z zp (by norm_num at zb; omega) (by simp; norm_num at zb; omega) zs
  have wm : w∈Q := source w wp (by norm_num at wb; omega) (by simp; norm_num at wb; omega) ws
  let F : Finset ℕ := {5,11,53,5087}
  have sub : F⊆Q := by simpa [F,insert_subset_iff] using And.intro five ⟨eleven,h53,h5087⟩
  have budget := normalized_budget valid odd E
  have known : (∑p∈F,(p+1).factorization 3)=6 := by decide +kernel
  have zf : z∉F := by simp only [F,mem_insert,mem_singleton]; norm_num at zb; omega
  have wf : w∉insert z F := by simp only [F,mem_insert,mem_singleton]; norm_num at wb; omega
  have all : insert w (insert z F) ⊆ Q := insert_subset_iff.mpr ⟨wm,insert_subset_iff.mpr ⟨zm,sub⟩⟩
  have low := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => (p+1).factorization 3)
    all (by intros; omega)
  rw [sum_insert wf,sum_insert zf,known] at low
  have zpay := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero z) zc
  have wpay := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero w) wc
  change 0<(z+1).factorization 3 at zpay
  change 0<(w+1).factorization 3 at wpay
  omega

end FermatPredecessorIndex

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3_H1_R1_H2_R1

/-- The paired-source predecessor with multiples of 113 removed. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ k m a : ℕ, a=padicValNat 2 m → 59<k → (2^(2^k)+1 : ℕ).Prime →
    Erdos1052.IsUnitaryPerfect m → (∀p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣m ↔ p=3) →
    m.factorization 3=11 → m.factorization (2^(2^k)+1)=0 → a+1=2^k →
    (∀j∈({4,6,10,14,21,22,29,46,55,69,82,91,94,106,117,119,121,131,166,183,194,226,303,375,411,443}:Finset ℕ),¬j∣k) →
    (∃z w : ℕ,z.Prime ∧ w.Prime ∧ z≠w ∧ z∣2^a+1 ∧ w∣2^a+1 ∧ 3∣z+1 ∧ 3∣w+1 ∧ 2^55≤z ∧ 2^55≤w) →
    19∣m → 31∣m → (¬113∣k) → k≤K

theorem main : H1 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3_H1_R1.H2 := by
  rintro ⟨K,residual⟩
  refine ⟨K,?_⟩
  intro k m a ha hk fermat perfect repeated eleven gone shape sieve pair h19 h31
  apply residual k m a ha hk fermat perfect repeated eleven gone shape sieve pair h19 h31
  have two : 2∣2^k := dvd_pow_self 2 (by omega : k≠0)
  have odd : Odd a := Nat.odd_iff.mpr (by omega)
  obtain ⟨Q,_,valid,five,elevenMem,_,E⟩ :=
    FermatLiftSources.E11FermatPredecessor.stripped_with_support m perfect repeated eleven
      (ElevenLeaves.five_dvd_unitary m perfect repeated eleven) (ha ▸ Nat.odd_iff.mp odd)
  rw [←ha] at E
  obtain ⟨z,w,zp,wp,zw,zs,ws,zc,wc,zb,wb⟩ := pair
  exact FermatPredecessorIndex.not_113_of_pair shape odd valid five elevenMem E
    zp wp zw zs ws zc wc zb wb

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3_H1_R1_H2_R1
