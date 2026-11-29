import GapLift32

namespace A056777OddSquarefreeThreeFive

set_option maxHeartbeats 1000000 in
theorem gapK_not_small (p q a b c K : ℤ)
    (hp : p % 5 = 2 ∨ p % 5 = 3) (hq : q % 5 = 2)
    (hqo : q % 8 = 3) (ha : a % 5 ≠ 0) (hb : b % 5 ≠ 0) (hc : c % 5 ≠ 0)
    (hL : 2 * (a + b + c) = (p ^ 2 + p + 1) * (q + 1) + 2 * p ^ 3)
    (hM : a * b + a * c + b * c + 1 = p ^ 3 * (p + q - 1) + (a + b + c))
    (hZ : a * b * c = p ^ 4 * q + 12)
    (hK : gapRemainder p q (a-q) + 2 * gapA p * K = 0) :
    ¬ (K = 4 ∨ K = 20 ∨ K = 36) := by
  let i₀ := smallResidue (p / 5) 5 (by decide)
  let i : Fin 10 := ⟨2*i₀.val + (p%5-2).toNat, by omega⟩
  let j := smallResidue (q / 5) 5 (by decide)
  let u := smallResidue a 25 (by decide)
  let v := smallResidue b 25 (by decide)
  have hi : (i₀.val : ℤ) = (p / 5) % 5 := smallResidue_spec _ _ _
  have hj : (j.val : ℤ) = (q / 5) % 5 := smallResidue_spec _ _ _
  have hu : (u.val : ℤ) = a % (25 : ℕ) := smallResidue_spec _ _ _
  have hv : (v.val : ℤ) = b % (25 : ℕ) := smallResidue_spec _ _ _
  have hi' : (i.val / 2 : ℕ) = i₀.val ∧ (i.val % 2 : ℕ) = (p%5-2).toNat := by
    change (2*i₀.val + (p%5-2).toNat)/2 = _ ∧
      (2*i₀.val + (p%5-2).toNat)%2 = _
    omega
  have hp' : (p : ZMod 25) = 5 * ((i.val / 2 : ℕ) : ZMod 25) +
      ((i.val % 2 : ℕ) : ZMod 25) + 2 := by
    have he : p = 5 * ((i.val / 2 : ℕ) : ℤ) + ((i.val % 2 : ℕ) : ℤ) + 2 + 25 * (p / 25) := by
      rw [hi'.1, hi'.2]
      omega
    have he' := congrArg (fun z : ℤ => (z : ZMod 25)) he
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
      show (25 : ZMod 25) = 0 by decide, zero_mul, add_zero] using he'
  have hq' : (q : ZMod 25) = 5 * (j.val : ZMod 25) + 2 := by
    have he : q = 5 * (j.val : ℤ) + 2 + 25 * (q / 25) := by omega
    have he' := congrArg (fun z : ℤ => (z : ZMod 25)) he
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
      show (25 : ZMod 25) = 0 by decide, zero_mul, add_zero] using he'
  have ha' : (a : ZMod 25) = (u.val : ZMod 25) := by
    have hcast := congrArg (fun z : ℤ => (z : ZMod 25)) hu
    exact (ZMod.intCast_mod a 25).symm.trans (by simpa only [Int.cast_natCast] using hcast.symm)
  have hb' : (b : ZMod 25) = (v.val : ZMod 25) := by
    have hcast := congrArg (fun z : ℤ => (z : ZMod 25)) hv
    exact (ZMod.intCast_mod b 25).symm.trans (by simpa only [Int.cast_natCast] using hcast.symm)
  have hhalf : 2*((q+1)/2) = q+1 := by omega
  have ht' : (((q+1)/2 : ℤ) : ZMod 25) = 13 * ((q : ZMod 25)+1) := by
    have ht := congrArg (fun z : ℤ => (z : ZMod 25)) hhalf
    push_cast at ht
    rw [← ht, ← mul_assoc, show (13 : ZMod 25)*2 = 1 by decide, one_mul]
  have hL' : c = (p^2+p+1)*((q+1)/2)+p^3-a-b := by
    have hh := congrArg (fun z : ℤ => (p^2+p+1)*z) hhalf
    nlinarith only [hh,hL]
  have hM' : a*b+a*c+b*c = p^4+p^3*q+(p^2+p+1)*((q+1)/2)-1 := by
    linear_combination hM + hL'
  have hca := congrArg (fun z : ℤ => (z : ZMod 25)) hL'
  have hma := congrArg (fun z : ℤ => (z : ZMod 25)) hM'
  have hza := congrArg (fun z : ℤ => (z : ZMod 25)) hZ
  push_cast at hca hma hza
  rw [ht',hp',hq',ha',hb'] at hca
  rw [ht',hp',hq',ha',hb',hca] at hma
  rw [hp',hq',ha',hb',hca] at hza
  have hua : u.val % 5 ≠ 0 := by omega
  have hvb : v.val % 5 ≠ 0 := by omega
  have hcunit : (c : ZMod 25).val % 5 ≠ 0 := by
    have hval : ((c : ZMod 25).val : ℤ) = c % 25 := ZMod.val_intCast (n := 25) c
    omega
  rw [hca] at hcunit
  have ht := residue25_verified i j u v
  simp [residue25, hua, hvb, hcunit, hma, hza] at ht
  have hka := congrArg (fun z : ℤ => (z : ZMod 25)) hK
  unfold gapRemainder gapA at hka
  push_cast at hka
  rw [hp',hq',ha'] at hka
  rintro (rfl | rfl | rfl)
  · apply ht.1.1
    convert hka using 1; ring
  · apply ht.1.2
    convert hka using 1; ring
  · apply ht.2
    convert hka using 1; ring

theorem gapK_ge_of_moments (p q a b c K : ℤ)
    (hp₄ : p % 4 = 3) (hq₈ : q % 8 = 3) (ha₂ : a % 2 = 1) (hb₂ : b % 2 = 1)
    (hp₅ : p % 5 = 2 ∨ p % 5 = 3) (hq₅ : q % 5 = 2)
    (ha₅ : a % 5 ≠ 0) (hb₅ : b % 5 ≠ 0) (hc₅ : c % 5 ≠ 0)
    (hL : 2 * (a + b + c) = (p ^ 2 + p + 1) * (q + 1) + 2 * p ^ 3)
    (hM : a * b + a * c + b * c + 1 = p ^ 3 * (p + q - 1) + (a + b + c))
    (hZ : a * b * c = p ^ 4 * q + 12)
    (hK : gapRemainder p q (a-q) + 2 * gapA p * K = 0)
    (hpos : 0 < K) :
    52 ≤ K := by
  have hm := gapK_mod16 p q a b c K hp₄ hq₈ ha₂ hb₂ hL hM hZ hK
  have hx := gapK_not_small p q a b c K hp₅ hq₅ hq₈ ha₅ hb₅ hc₅ hL hM hZ hK
  omega

theorem gapK_exists_of_negative_remainder (p q a b c : ℤ) (hp : 3 ≤ p)
    (hp₄ : p % 4 = 3) (hq₈ : q % 8 = 3) (ha₂ : a % 2 = 1) (hb₂ : b % 2 = 1)
    (hp₅ : p % 5 = 2 ∨ p % 5 = 3) (hq₅ : q % 5 = 2)
    (ha₅ : a % 5 ≠ 0) (hb₅ : b % 5 ≠ 0) (hc₅ : c % 5 ≠ 0)
    (hL : 2 * (a + b + c) = (p ^ 2 + p + 1) * (q + 1) + 2 * p ^ 3)
    (hM : a * b + a * c + b * c + 1 = p ^ 3 * (p + q - 1) + (a + b + c))
    (hZ : a * b * c = p ^ 4 * q + 12)
    (hneg : gapRemainder p q (a-q) < 0) :
    ∃ K : ℤ, 52 ≤ K ∧ gapRemainder p q (a-q) + 2 * gapA p * K = 0 := by
  obtain ⟨w,hw⟩ := gapRemainder_dvd p q a b c hL hM hZ
  have hAodd : gapA p % 2 = 1 := by
    unfold gapA
    simp [pow_two, Int.add_emod, Int.sub_emod, Int.mul_emod, show p % 2 = 1 by omega]
  have hReven : gapRemainder p q (a-q) % 2 = 0 := by
    let d := a-q
    have hR : gapRemainder p q d =
        2 * (-(2*d^2+3*d)*p-2*d*p*q+d*q^2+2*d^2*q+d^3+2*d-12) := by
      unfold gapRemainder
      ring
    change gapRemainder p q d % 2 = 0
    rw [hR]
    omega
  have hmod := congrArg (fun w : ℤ => w % 2) hw
  change gapRemainder p q (a-q) % 2 = (gapA p * w) % 2 at hmod
  rw [hReven, Int.mul_emod, hAodd, one_mul, Int.emod_emod] at hmod
  have he : w = 2*(w/2) := by omega
  have hK : gapRemainder p q (a-q) + 2 * gapA p * (-(w/2)) = 0 := by
    linear_combination hw + gapA p * he
  have hA : 0 ≤ gapA p := by
    unfold gapA
    nlinarith [sq_nonneg p]
  have hpos : 0 < -(w/2) := by
    by_contra! h
    have ht := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*gapA p by omega) h
    linarith only [hK,hneg,ht]
  exact ⟨-(w/2), gapK_ge_of_moments p q a b c _ hp₄ hq₈ ha₂ hb₂ hp₅ hq₅
    ha₅ hb₅ hc₅ hL hM hZ hK hpos, hK⟩

#print axioms gapK_not_small
#print axioms gapK_ge_of_moments
#print axioms gapK_exists_of_negative_remainder
end A056777OddSquarefreeThreeFive
