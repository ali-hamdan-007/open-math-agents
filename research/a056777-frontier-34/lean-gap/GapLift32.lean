import GapTables
import GapResidues
import Mathlib.Tactic.NormNum

namespace A056777OddSquarefreeThreeFive

def smallResidue (x : ℤ) (n : ℕ) (hn : 0 < n) : Fin n :=
  ⟨(x % n).toNat, by
    have h := Int.emod_lt_of_pos x (show (0 : ℤ) < n by omega)
    omega⟩

theorem smallResidue_spec (x : ℤ) (n : ℕ) (hn : 0 < n) :
    ((smallResidue x n hn).val : ℤ) = x % n := by
  change ((x % n).toNat : ℤ) = x % n
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

set_option maxHeartbeats 1000000 in
theorem gapK_mod16 (p q a b c K : ℤ)
    (hp : p % 4 = 3) (hq : q % 8 = 3) (ha : a % 2 = 1) (hb : b % 2 = 1)
    (hL : 2 * (a + b + c) = (p ^ 2 + p + 1) * (q + 1) + 2 * p ^ 3)
    (hM : a * b + a * c + b * c + 1 = p ^ 3 * (p + q - 1) + (a + b + c))
    (hZ : a * b * c = p ^ 4 * q + 12)
    (hK : gapRemainder p q (a-q) + 2 * gapA p * K = 0) :
    K % 16 = 4 := by
  let i := smallResidue (p / 4) 8 (by decide)
  let j := smallResidue (q / 8) 8 (by decide)
  let u := smallResidue (a / 2) 16 (by decide)
  let v := smallResidue (b / 2) 16 (by decide)
  have hi := smallResidue_spec (p / 4) 8 (by decide)
  have hj := smallResidue_spec (q / 8) 8 (by decide)
  have hu := smallResidue_spec (a / 2) 16 (by decide)
  have hv := smallResidue_spec (b / 2) 16 (by decide)
  change (i.val : ℤ) = (p / 4) % 8 at hi
  change (j.val : ℤ) = (q / 8) % 8 at hj
  change (u.val : ℤ) = (a / 2) % 16 at hu
  change (v.val : ℤ) = (b / 2) % 16 at hv
  have hp' : (p : ZMod 32) = 4 * (i.val : ZMod 32) + 3 := by
    have he : p = 4 * (i.val : ℤ) + 3 + 32 * (p / 32) := by omega
    have hc := congrArg (fun z : ℤ => (z : ZMod 32)) he
    push_cast at hc
    simpa only [show (32 : ZMod 32) = 0 by decide,
      show (64 : ZMod 32) = 0 by decide, zero_mul, add_zero] using hc
  have hq' : (q : ZMod 32) = 2 * (4 * (j.val : ZMod 32) + 2) - 1 := by
    have he : q = 2 * (4 * (j.val : ℤ) + 2) - 1 + 64 * (q / 64) := by omega
    have hc := congrArg (fun z : ℤ => (z : ZMod 32)) he
    push_cast at hc
    simpa only [show (32 : ZMod 32) = 0 by decide,
      show (64 : ZMod 32) = 0 by decide, zero_mul, add_zero] using hc
  have ht' : (((q + 1) / 2 : ℤ) : ZMod 32) = 4 * (j.val : ZMod 32) + 2 := by
    have he : (q+1)/2 = 4 * (j.val : ℤ) + 2 + 32 * (q / 64) := by omega
    have hc := congrArg (fun z : ℤ => (z : ZMod 32)) he
    push_cast at hc
    simpa only [show (32 : ZMod 32) = 0 by decide,
      show (64 : ZMod 32) = 0 by decide, zero_mul, add_zero] using hc
  have ha' : (a : ZMod 32) = 2 * (u.val : ZMod 32) + 1 := by
    have he : a = 2 * (u.val : ℤ) + 1 + 32 * (a / 32) := by omega
    have hc := congrArg (fun z : ℤ => (z : ZMod 32)) he
    push_cast at hc
    simpa only [show (32 : ZMod 32) = 0 by decide,
      show (64 : ZMod 32) = 0 by decide, zero_mul, add_zero] using hc
  have hb' : (b : ZMod 32) = 2 * (v.val : ZMod 32) + 1 := by
    have he : b = 2 * (v.val : ℤ) + 1 + 32 * (b / 32) := by omega
    have hc := congrArg (fun z : ℤ => (z : ZMod 32)) he
    push_cast at hc
    simpa only [show (32 : ZMod 32) = 0 by decide,
      show (64 : ZMod 32) = 0 by decide, zero_mul, add_zero] using hc
  have hhalf : 2*((q+1)/2) = q+1 := by omega
  have hL' : c = (p^2+p+1)*((q+1)/2)+p^3-a-b := by
    have hh := congrArg (fun z : ℤ => (p^2+p+1)*z) hhalf
    nlinarith only [hh,hL]
  have hM' : a*b+a*c+b*c = p^4+p^3*q+(p^2+p+1)*((q+1)/2)-1 := by
    linear_combination hM + hL'
  have hc' := congrArg (fun z : ℤ => (z : ZMod 32)) hL'
  have hm' := congrArg (fun z : ℤ => (z : ZMod 32)) hM'
  have hz' := congrArg (fun z : ℤ => (z : ZMod 32)) hZ
  push_cast at hc' hm' hz'
  rw [hp',ht',ha',hb'] at hc'
  rw [hp',hq',ht',ha',hb',hc'] at hm'
  rw [hp',hq',ha',hb',hc'] at hz'
  have ht := residue32_verified i j u v
  simp only [residue32, Id.run_pure, hm', hz', beq_self_eq_true, Bool.and_self,
    Bool.not_true, Bool.false_or] at ht
  have hfloat : ((gapRemainder p q (a-q) + 8*gapA p : ℤ) : ZMod 32) = 0 := by
    unfold gapRemainder gapA
    push_cast
    rw [hp',hq',ha']
    apply beq_iff_eq.mp
    convert ht using 3; ring
  have h32 : (32 : ℤ) ∣ gapRemainder p q (a-q) + 8*gapA p :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hfloat
  obtain ⟨r,hr⟩ := h32
  have rEq : gapA p * (K-4) = -16*r := by
    nlinarith only [hK,hr]
  have hAodd : gapA p % 2 = 1 := by
    unfold gapA
    simp [pow_two, Int.add_emod, Int.sub_emod, Int.mul_emod, show p % 2 = 1 by omega]
  have hAinvert : ∃ B t : ℤ, gapA p * B = 1 + 16*t := by
    let A := gapA p
    obtain ⟨j, hj⟩ : ∃ j : ℤ, A = 2*j+1 := by
      exact ⟨A/2, by omega⟩
    have hEven : ∃ z : ℤ, j*(j+1) = 2*z := by
      rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with he|ho
      · have he' : j = 2*(j/2) := by omega
        exact ⟨(j/2)*(j+1), by linear_combination (j+1)*he'⟩
      · have ho' : j+1 = 2*((j+1)/2) := by omega
        exact ⟨j*((j+1)/2), by linear_combination j*ho'⟩
    obtain ⟨z,hz⟩ := hEven
    refine ⟨A^3, 4*z^2+z, ?_⟩
    change A*A^3 = _
    rw [hj]
    linear_combination (16*j^2 + 16*j + 32*z + 8)*hz
  obtain ⟨B,t,hB⟩ := hAinvert
  have hres : K-4 = 16 * (-r*B-t*(K-4)) := by
    linear_combination B*rEq - (K-4)*hB
  omega

#print axioms gapK_mod16
end A056777OddSquarefreeThreeFive
