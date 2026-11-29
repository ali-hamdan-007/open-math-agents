import UpstreamElevenExcerpt
import E11NoElevenModFour

/- This local check reconstructs the exact normalized support using the compiled
   older ancestor and the genuine 11-forcing proof extracted from the merged file. -/
open Finset Erdos1052E11
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3 (setup3 strip_subset3)

namespace FermatPredecessorCheck

private theorem local_support {n a : ℕ} (ha : a=padicValNat 2 n) (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (eleven : n.factorization 3=11)
    (nineteen : 19∣n) (thirtyOne : 31∣n) (odd : Odd a) (large : 10≤a) :
    ∃ Q : Finset ℕ, (∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3) ∧ 5∈Q ∧ 11∈Q ∧ 19∈Q ∧ 31∈Q ∧ Disjoint Q ({3,7,17,67,83,331,661}:Finset ℕ) ∧
      (2^a+1)*8192*(∏q∈Q,(q+1))=2^(a+1)*6561*(∏q∈Q,q) := by
  classical
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r∈({3}: Finset ℕ))
  obtain ⟨valid,h3,E⟩ := setup3 perfect repeated
  rw [eleven,←ha] at E
  change (2^a+1)*(1+3^11)*(∏p∈P,(p+1))=2^(a+1)*3^11*(∏p∈P,p) at E
  have fixed := (fixedSix_closed valid E).1
  let Q := P \ fixedSix
  have h19 : 19∈P := by
    have hp : 19∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,nineteen,perfect.2.ne'⟩
    simp [P,hp]
  obtain ⟨child,_⟩ := facts valid (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  have h5 : 5∈P := child 5 (by decide) (by decide) (by decide) 19 h19 (by decide)
  have strip := strip_subset3 fixed E
  have cv1 : (1+3^11)*(∏q∈fixedSix,(q+1))=8192*3909246660963 := by decide +kernel
  have cv2 : 3^11*(∏q∈fixedSix,q)=6561*3909246660963 := by decide +kernel
  rw [cv1,cv2] at strip
  have normalized : (2^a+1)*8192*(∏q∈Q,(q+1))=2^(a+1)*6561*(∏q∈Q,q) := by
    change (2^a+1)*(8192*3909246660963)*(∏q∈Q,(q+1))=2^(a+1)*(6561*3909246660963)*(∏q∈Q,q) at strip
    nlinarith only [strip]
  have V (p : ℕ) (hp : p∈Q) := valid p (mem_sdiff.mp hp).1
  have three (p : ℕ) (hp : p∈Q) : p≠3 := by
    rintro rfl
    exact h3 (mem_sdiff.mp hp).1
  have h11 : 11∈Q := by
    apply FermatLiftSources.E1052ElevenForced.eleven_after_strip large (Nat.odd_iff.mp odd) _ normalized
    intro p hp
    have outside := (mem_sdiff.mp hp).2
    exact ⟨(V p hp).1,(V p hp).2,three p hp,fun e => outside (by simp [fixedSix,e]),
      fun e => outside (by simp [fixedSix,e])⟩
  have h31 : 31∈P := by
    have hp : 31∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,thirtyOne,perfect.2.ne'⟩
    simp [P,hp]
  have ban : Disjoint Q ({3,7,17,67,83,331,661}:Finset ℕ) := by
    apply Finset.disjoint_left.mpr
    intro q hq hd
    rcases Finset.mem_insert.mp hd with eq|other
    · exact three q hq eq
    · exact (mem_sdiff.mp hq).2 other
  exact ⟨Q,fun p hp => ⟨(V p hp).1,(V p hp).2,three p hp⟩,
    mem_sdiff.mpr ⟨h5,by decide⟩,h11,mem_sdiff.mpr ⟨h19,by decide⟩,
    mem_sdiff.mpr ⟨h31,by decide⟩,ban,normalized⟩

end FermatPredecessorCheck

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3_H1_R1
def H2 : Prop :=
  ∃ K : ℕ, ∀ k m a : ℕ, a=padicValNat 2 m → 59<k → (2^(2^k)+1 : ℕ).Prime →
    Erdos1052.IsUnitaryPerfect m → (∀p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣m ↔ p=3) →
    m.factorization 3=11 → m.factorization (2^(2^k)+1)=0 → a+1=2^k →
    (∀j∈({4,6,10,14,21,22,29,46,55,69,82,91,94,106,117,119,121,131,166,183,194,226,303,375,411,443}:Finset ℕ),¬j∣k) →
    (∃z w : ℕ,z.Prime ∧ w.Prime ∧ z≠w ∧ z∣2^a+1 ∧ w∣2^a+1 ∧ 3∣z+1 ∧ 3∣w+1 ∧ 2^55≤z ∧ 2^55≤w) →
    19∣m → 31∣m → k≤K

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3_H1_R1

/-! A reduction of the paired-source index bound to the size of binary roots
and a finite closed-support exclusion. The mathematical proofs of both
obligations are recorded in PairedSourceBound.md. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3_H1_R1_H2_R1
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts S_sq prime_dvd_prime_pow)

/-- Every ordinary binary-source prime in the normalized configuration
has size at least four times the index plus three. -/
def H1 : Prop :=
  ∀ (k a : ℕ) (Q : Finset ℕ), 59<k → a+1=2^k → ¬4∣k → ¬6∣k →
    (∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) → 5∈Q → 19∈Q →
    (2^a+1)*8192*(∏p∈Q,(p+1))=2^(a+1)*6561*(∏p∈Q,p) →
    ∀r : ℕ,r.Prime → r≠3 → r∣2^a+1 → 4*k+3≤r

/-- The closed ordinary support of cost at most five cannot attain
the rational abundance interval of width two to the minus 105. -/
def H2 : Prop :=
  ∀ T : Finset ℕ, (∀p∈T,p.Prime ∧ p≠2 ∧ p≠3) →
    ({5,11,19,31}:Finset ℕ)⊆T → Disjoint T ({3,7,17,67,83,331,661}:Finset ℕ) →
    (∑p∈T,(p+1).factorization 3)≤5 →
    (∀p∈T,∀q : ℕ,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T) →
    (∀q∈T,∀p∈T,∀r∈T,q∣p+1 → q∣r+1 → p=r) →
    (∀p∈T,∀q : ℕ,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) →
    6561/4096-1/(2:ℚ)^105≤(∏p∈T,(((p:ℚ)+1)/p)) →
    (∏p∈T,(((p:ℚ)+1)/p))≤6561/4096 → False

private theorem normalized_budget {a : ℕ} {Q : Finset ℕ}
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

private theorem double_erase_window {A B C X Z V : ℚ}
    (aa : 0≤A) (bb : 0≤B) (cc : 0≤C)
    (hx : (2:ℚ)^109≤X) (hz : (2:ℚ)^107≤Z) (hv : (2:ℚ)^107≤V)
    (eqA : A*(X+1)=(6561/4096)*X)
    (eqB : A*Z=B*(Z+1)) (eqC : B*V=C*(V+1)) :
    6561/4096-1/(2:ℚ)^105≤C ∧ C≤6561/4096 := by
  have px : 0<(2:ℚ)^109 := by norm_num
  have pos : 0<(2:ℚ)^107 := by norm_num
  have one : (6561/4096-A)*X=A := by nlinarith only [eqA]
  have two : (A-B)*Z=B := by nlinarith only [eqB]
  have three : (B-C)*V=C := by nlinarith only [eqC]
  have dx := nonneg_of_mul_nonneg_left (one ▸ aa) (px.trans_le hx)
  have dz := nonneg_of_mul_nonneg_left (two ▸ bb) (pos.trans_le hz)
  have dv := nonneg_of_mul_nonneg_left (three ▸ cc) (pos.trans_le hv)
  have x := mul_le_mul_of_nonneg_left hx dx
  have z := mul_le_mul_of_nonneg_left hz dz
  have v := mul_le_mul_of_nonneg_left hv dv
  rw [one] at x
  rw [two] at z
  rw [three] at v
  norm_num at x z v ⊢
  constructor <;> linarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem erase_amount {R : Finset ℕ} {z : ℕ} (hz : z∈R) (pos : 0<z) :
    (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) R*(z:ℚ)=(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) (R.erase z)*((z:ℚ)+1) := by
  let f := fun t : ℕ => ((t:ℚ)+1)/t
  have prod := mul_prod_erase R f hz
  change (((z:ℚ)+1)/z)*(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) (R.erase z)=(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) R at prod
  have zp : (z:ℚ)≠0 := by exact_mod_cast pos.ne'
  rw [←prod]
  field_simp


set_option maxHeartbeats 4000000 in
private theorem bounded (size : H1) (exclude : H2) {k a z w : ℕ} {Q : Finset ℕ}
    (hk : 59<k) (shape : a+1=2^k) (four : ¬4∣k) (six : ¬6∣k)
    (hQ : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (five : 5∈Q) (eleven : 11∈Q) (nineteen : 19∈Q) (thirtyOne : 31∈Q)
    (bans : Disjoint Q ({3,7,17,67,83,331,661}:Finset ℕ))
    (E : (2^a+1)*8192*(∏p∈Q,(p+1))=2^(a+1)*6561*(∏p∈Q,p))
    (odd : Odd a) (zp : z.Prime) (wp : w.Prime) (different : z≠w)
    (zs : z∣2^a+1) (ws : w∣2^a+1) (zc : 3∣z+1) (wc : 3∣w+1)
    (z55 : 2^55≤z) (w55 : 2^55≤w) : k≤2^105 := by
  classical
  by_contra! beyond
  have sized := size k a Q hk shape four six hQ five nineteen E
  have zbig := sized z zp (by norm_num at z55; omega) zs
  have wbig := sized w wp (by norm_num at w55; omega) ws
  have large : 109≤a := by
    have aux := Nat.pow_le_pow_right (n:=2) (by decide) (show 7≤k by omega)
    norm_num at aux
    omega
  have pair (p : ℕ) (hp : p∈Q) := And.intro (hQ p hp).1 (hQ p hp).2.1
  have bk : ∀q : ℕ,q.Prime → q∣6561 → q∈({3}:Finset ℕ) :=
    prime_dvd_prime_pow (e:=8) Nat.prime_three
  obtain ⟨child,root,unique,separate,_,_,_,_⟩ := facts pair bk E
  have zR : z∈Q := root z zp (by norm_num at z55; omega) (by simp; norm_num at z55; omega) zs
  have wR : w∈Q := root w wp (by norm_num at w55; omega) (by simp; norm_num at w55; omega) ws
  let U := Q.erase z
  let T := U.erase w
  have iu : U⊆Q := erase_subset _ _
  have it : T⊆U := erase_subset _ _
  have inc := it.trans iu
  have wm : w∈U := mem_erase.mpr ⟨different.symm,wR⟩
  have small {p : ℕ} (p40 : p≤40) (hq : p∈Q) : p∈T := mem_erase.mpr
    ⟨by norm_num at w55; omega,mem_erase.mpr ⟨by norm_num at z55; omega,hq⟩⟩
  have global := normalized_budget hQ odd E
  have sumZ := sum_erase_add Q (fun p : ℕ => (p+1).factorization 3) zR
  have sumW := sum_erase_add U (fun p : ℕ => (p+1).factorization 3) wm
  have firstCost := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero z) zc
  have secondCost := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero w) wc
  change 0<(z+1).factorization 3 at firstCost
  change 0<(w+1).factorization 3 at secondCost
  have cost : (∑p∈T,(p+1).factorization 3)≤5 := by
    change (∑p∈U,(p+1).factorization 3)+(z+1).factorization 3=∑p∈Q,(p+1).factorization 3 at sumZ
    change (∑p∈T,(p+1).factorization 3)+(w+1).factorization 3=∑p∈U,(p+1).factorization 3 at sumW
    omega
  have clipped (p : ℕ) (hp : p∈T) (q : ℕ) (pq : q.Prime) (n2 : q≠2) (n3 : q≠3) (d : q∣p+1) : q∈T := by
    have nr : q∈Q := child q pq n2 (by simpa using n3) p (inc hp) d
    have nz : q≠z := by rintro rfl; exact separate q pq n2 (by simpa using n3) zs p (inc hp) d
    have nw : q≠w := by rintro rfl; exact separate q pq n2 (by simpa using n3) ws p (inc hp) d
    exact mem_erase.mpr ⟨nw,mem_erase.mpr ⟨nz,nr⟩⟩
  have square (p : ℕ) (hp : p∈T) (q : ℕ) (qp : q.Prime) (q2 : q≠2) (q3 : q≠3) (_ : q∣p+1) :
      ¬q^2∣p+1 := by
    intro bad
    have hd := (show q*q∣p+1 by simpa [pow_two] using bad).trans
      (dvd_prod_of_mem (fun t : ℕ => t+1) (inc hp))
    exact S_sq pair bk E qp q2 (by simpa using q3) (hd.mul_left _)
  have pos (G : Finset ℕ) : 0≤(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) G := prod_nonneg (fun i _ => by positivity)
  have ax : (2:ℚ)^109≤(2:ℚ)^a := pow_le_pow_right₀ (by norm_num) large
  have az : (2:ℚ)^107≤z := by exact_mod_cast (show 2^107≤z by norm_num at beyond ⊢; omega)
  have aw : (2:ℚ)^107≤w := by exact_mod_cast (show 2^107≤w by norm_num at beyond ⊢; omega)
  have relation : (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) Q*((2:ℚ)^a+1)=(6561/4096)*(2:ℚ)^a := by
    have hprod : (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) Q=((∏q∈Q,(q+1):ℕ):ℚ)/((∏q∈Q,q:ℕ):ℚ) := by
      dsimp only
      push_cast
      rw [←prod_div_distrib]
    rw [hprod]
    have quo : (0:ℚ)<((∏q∈Q,q:ℕ):ℚ) := by exact_mod_cast (prod_pos (fun q h => (hQ q h).1.pos))
    have cast : ((2:ℚ)^a+1)*8192*((∏q∈Q,(q+1):ℕ):ℚ) =
        (2:ℚ)^(a+1)*6561*((∏q∈Q,q:ℕ):ℚ) := by exact_mod_cast E
    rw [pow_succ] at cast
    field_simp
    nlinarith only [cast]
  have window := double_erase_window (pos Q) (pos U) (pos T) ax az aw relation
    (erase_amount zR zp.pos) (erase_amount wm wp.pos)
  have base : ({5,11,19,31}:Finset ℕ)⊆T := by
    simp [insert_subset_iff,small (by decide : 5≤40) five,small (by decide : 11≤40) eleven,
      small (by decide : 19≤40) nineteen,small (by decide : 31≤40) thirtyOne]
  exact exclude T (fun p hp => hQ p (inc hp)) base (bans.mono_left inc) cost clipped
    (fun q hq p hp r hr => unique q (hQ q (inc hq)).1 (hQ q (inc hq)).2.1
      (by simpa using (hQ q (inc hq)).2.2) p (inc hp) r (inc hr)) square window.1 window.2

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3_H1_R1.H2 := by
  intro size exclude
  refine ⟨2^105,?_⟩
  intro k m a ha hk _ perfect repeated eleven _ shape sieve pair hn19 hn31
  have two : 2∣2^k := dvd_pow_self 2 (by omega : k≠0)
  have odd : Odd a := Nat.odd_iff.mpr (by omega)
  have four := sieve 4 (by decide)
  have six := sieve 6 (by decide)
  have large : 55≤a := by
    have aux := Nat.pow_le_pow_right (n:=2) (by decide) (show 6≤k by omega)
    norm_num at aux
    omega
  obtain ⟨z,w,zp,wp,zw,zs,ws,zc,wc,zb,wb⟩ := pair
  obtain ⟨Q,valid,five,elevenMem,h19,h31,bans,E⟩ :=
    FermatPredecessorCheck.local_support ha perfect repeated eleven hn19 hn31 odd (by omega : 10≤a)
  exact bounded size exclude hk shape four six valid five elevenMem h19 h31 bans E
    odd zp wp zw zs ws zc wc zb wb

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3_H1_R1_H2_R1

#print axioms OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3_H1_R1_H2_R1.main
