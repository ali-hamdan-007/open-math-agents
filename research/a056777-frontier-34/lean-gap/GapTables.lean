import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Basic

namespace A056777OddSquarefreeThreeFive

def residue32 (i j : Fin 8) (u v : Fin 16) : Bool := Id.run do
  let p : ZMod 32 := 4 * (i.val : ZMod 32) + 3
  let half : ZMod 32 := 4 * (j.val : ZMod 32) + 2
  let q := 2 * half - 1
  let h := p^2+p+1
  let a : ZMod 32 := 2 * (u.val : ZMod 32) + 1
  let b : ZMod 32 := 2 * (v.val : ZMod 32) + 1
  let c := h*half + p^3 - a - b
  let d := a-q
  let R := -(4*d^2+6*d)*p - 4*d*p*q + 2*d*q^2 + 4*d^2*q + 2*d^3 + 4*d - 24
  return !((a*b+a*c+b*c == p^4+p^3*q+h*half-1) && (a*b*c == p^4*q+12)) ||
    (R + 8*(h-2) == 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem residue32_verified : ∀ (i j : Fin 8) (u v : Fin 16), residue32 i j u v = true := by
  decide +kernel

def residue25 (i : Fin 10) (j : Fin 5) (u v : Fin 25) : Bool := Id.run do
  let p : ZMod 25 := 5 * ((i.val / 2 : ℕ) : ZMod 25) + ((i.val % 2 : ℕ) : ZMod 25) + 2
  let q : ZMod 25 := 5 * (j.val : ZMod 25) + 2
  let h := p^2+p+1
  let half := 13 * (q+1)
  let a : ZMod 25 := u.val
  let b : ZMod 25 := v.val
  let c := h*half + p^3 - a - b
  if a.val % 5 == 0 || b.val % 5 == 0 || c.val % 5 == 0 then
    return true
  let d := a-q
  let R := -(4*d^2+6*d)*p - 4*d*p*q + 2*d*q^2 + 4*d^2*q + 2*d^3 + 4*d - 24
  return !((a*b+a*c+b*c == p^4+p^3*q+h*half-1) && (a*b*c == p^4*q+12)) ||
    !((R + 8*(h-2) == 0) || (R + 40*(h-2) == 0) || (R + 72*(h-2) == 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem residue25_verified : ∀ (i : Fin 10) (j : Fin 5) (u v : Fin 25),
    residue25 i j u v = true := by
  decide +kernel

#print axioms residue32_verified
#print axioms residue25_verified

end A056777OddSquarefreeThreeFive
