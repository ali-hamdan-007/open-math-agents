import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.ReduceModChar

namespace Erdos1052NonliftingCore

/-- Uniform parity on all odd-power divisors excludes lifting in the exponent. -/
theorem no_lifting {p x j : ℕ} (hp : p.Prime) (hop : Odd p) (hj : Odd j)
    (hd : p ∣ x+1)
    (uniform : ∀ D : ℕ, D ∣ j → padicValNat p (x^D+1) % 2 = padicValNat p (x+1) % 2) :
    ¬ p ∣ j ∧ padicValNat p (x^j+1) = padicValNat p (x+1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hnx : ¬ p ∣ x := fun hpx => hp.not_dvd_one ((Nat.dvd_add_right hpx).mp hd)
  have hstep : padicValNat p (x^p+1) = padicValNat p (x+1)+1 := by
    simpa only [one_pow, padicValNat.self hp.one_lt] using (padicValNat.pow_add_pow hop hd hnx hop)
  have hnp : ¬ p ∣ j := by
    intro hc
    have hh := uniform p hc
    omega
  refine ⟨hnp, ?_⟩
  simpa only [one_pow, padicValNat.eq_zero_of_not_dvd hnp, Nat.add_zero] using
    (padicValNat.pow_add_pow hop hd hnx hj)

/-- The exceptional seed is a simple divisor of its Fermat number in the dyadic component. -/
theorem exceptional_residue :
    (2 : ZMod (167772161^2))^(2^23 : ℕ)+1=13100091907207752 := by reduce_mod_char

#print axioms no_lifting
#print axioms exceptional_residue

end Erdos1052NonliftingCore
