import Mathlib.FieldTheory.Finite.Basic

namespace FermatEnum

-- Repeated squaring follows the A078680 Proth certificate verifier.
def modPower (a n m : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
    (fun b _ t => (if b then a * (t * t) else t * t) % m) n

theorem cast_modPower (a n m : ℕ) :
    (modPower a n m : ZMod m) = (a : ZMod m) ^ n := by
  induction n using Nat.binaryRec with
  | zero => simp [modPower, ZMod.natCast_mod]
  | bit b n ih =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    change (((if b then a * (modPower a n m * modPower a n m)
      else modPower a n m * modPower a n m) % m : ℕ) : ZMod m) =
      (a : ZMod m) ^ (n.bit b)
    rw [ZMod.natCast_mod]
    cases b
    · simp [Nat.bit, two_mul, pow_add, ih]
    · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]

theorem modPower_lt (a n m : ℕ) (hm : 0 < m) : modPower a n m < m := by
  induction n using Nat.binaryRec with
  | zero => exact Nat.mod_lt _ hm
  | bit b n _ =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    exact Nat.mod_lt _ hm

/-- A modular-power certificate independent of Fermat's little theorem. -/
theorem modPower_spec (a n m : ℕ) (hm : 0 < m) :
    modPower a n m = a ^ n % m := by
  have h := (ZMod.natCast_eq_natCast_iff' _ _ m).mp
    (show (modPower a n m : ZMod m) = (a ^ n : ℕ) by
      rw [cast_modPower, Nat.cast_pow])
  rwa [Nat.mod_eq_of_lt (modPower_lt _ _ _ hm)] at h

def trialDivisors : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

def fermatBases : List ℕ := [2, 3, 5, 7]

def primeFilter (q : ℕ) : Bool :=
  trialDivisors.all (fun d => q == d || q % d != 0) &&
    fermatBases.all (fun a => modPower a q q == a % q)

theorem primeFilter_of_prime {q : ℕ} (hq : q.Prime) : primeFilter q = true := by
  unfold primeFilter
  rw [Bool.and_eq_true]
  constructor
  · apply List.all_eq_true.mpr
    intro d hd
    have hn : d ≠ 1 := by
      intro h
      subst d
      exact (by decide : 1 ∉ trialDivisors) hd
    by_cases h : q % d = 0
    · have he := (hq.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h)).resolve_left hn
      simp [he]
    · simp [h]
  · apply List.all_eq_true.mpr
    intro a _
    haveI : Fact q.Prime := ⟨hq⟩
    have h := (ZMod.natCast_eq_natCast_iff' _ _ q).mp
      (show (modPower a q q : ZMod q) = (a : ZMod q) by
        rw [cast_modPower, ZMod.pow_card])
    rw [Nat.mod_eq_of_lt (modPower_lt _ _ _ hq.pos)] at h
    simp [h]

example : primeFilter 5 = true := by decide
example : modPower 2 341 341 = 2 := by decide
example : modPower 3 341 341 = 168 := by decide
example : primeFilter 341 = false := by decide

end FermatEnum

#print axioms FermatEnum.primeFilter_of_prime
