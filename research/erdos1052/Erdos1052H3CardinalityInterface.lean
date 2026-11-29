import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.NumberTheory.Padics.PadicVal.Defs

/-!
The live H3 antecedent from PR #42414, factored out so its consequences can
be combined without changing the branch hypotheses.
-/

namespace Erdos1052H3CardinalityInterface

open scoped BigOperators

/-- The kernel admissibility predicate appearing negated in the live H3 statement. -/
def Admissible (S : Finset ℕ) : Prop :=
  (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097

/-- The live H3 antecedent with an arbitrary conclusion and a parameter for unitary perfection. -/
def OnLiveH3 (IsUnitaryPerfect : ℕ → Prop) (C : ℕ → Finset ℕ → Prop) : Prop :=
  ∀ n : ℕ, IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ Admissible S →
    ¬ 3 ∣ n → padicValNat 2 n % 8 = 0 → 488 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (∀ t : ℕ, 2 ≤ t → 2 ^ t ∣ padicValNat 2 n → ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
      2 ^ (t + 2) ∣ q - 1) →
    (∃ z ∈ S, z % 3 = 2 ∧ 257 ≤ z ∧ z % 96 = 65 ∧ Odd ((2 ^ padicValNat 2 n + 1).factorization z) ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ Odd ((1 + q ^ n.factorization q).factorization z)) →
    (padicValNat 2 n % 16 = 8 → 257 ∈ S) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    (padicValNat 2 n % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) →
    (padicValNat 2 n % 128 = 64 → 274177 ∣ n ∧ 67280421310721 ∈ S) →
    (257 ∈ S →
      (n.factorization 257 % 4 = 2 → 5 ∈ S) ∧
      (n.factorization 257 % 8 = 4 → 17 ∈ S) ∧
      (n.factorization 257 % 16 = 8 → 1601 ∈ S ∧ 15377 ∈ S) ∧
      (n.factorization 257 % 32 = 16 → 25409 ∈ S)) →
    (65537 ∈ S →
      (n.factorization 65537 % 4 = 2 → 5 ∈ S ∧ 8681 ∈ S) ∧
      (n.factorization 65537 % 8 = 4 → 17 ∈ S) ∧
      (n.factorization 65537 % 16 = 8 → 257 ∈ S ∧ 311537 ∈ S)) →
    (641 ∈ S →
      (n.factorization 641 % 8 = 4 → 81569 ∈ S ∧ 1034849 ∈ S) ∧
      (n.factorization 641 % 16 = 8 → 17 ∈ S)) →
    5 ∈ S → n.factorization 7 ≠ 1 →
    5 ^ 2 ∣ ∏ q ∈ (n.primeFactors.erase 2).erase 5, (1 + q ^ n.factorization q) →
    C n S

/-- The live H3 conclusion with a parameter for unitary perfection. -/
def H3 (IsUnitaryPerfect : ℕ → Prop) : Prop :=
  ∃ A : ℕ, OnLiveH3 IsUnitaryPerfect (fun n _ => padicValNat 2 n ≤ A)

/-- The condition `5 ∈ S` already contradicts the admissibility used by the other branch. -/
theorem not_admissible_of_five_mem {S : Finset ℕ} (h5 : 5 ∈ S) : ¬ Admissible S := by
  intro hs
  exact (by decide : ¬ 128 ≤ (5 : ℕ)) (hs.1 5 h5).1

/-- Incompatible card bounds on the same live H3 antecedent prove any conclusion there. -/
theorem onLiveH3_of_card_bounds {IsUnitaryPerfect : ℕ → Prop} {C : ℕ → Finset ℕ → Prop}
    {l u : ℕ} (hlu : u < l)
    (hl : OnLiveH3 IsUnitaryPerfect (fun _ S => l ≤ S.card))
    (hu : OnLiveH3 IsUnitaryPerfect (fun _ S => S.card ≤ u)) :
    OnLiveH3 IsUnitaryPerfect C := by
  intro n hn S hS hcard hnad h3 ha8 ha488 hsimple heven hodd hsource horder
    hwitness h257 h65537 h641 h64 hprop257 hprop65537 hprop641 h5 h7 h5source
  have hlo := hl n hn S hS hcard hnad h3 ha8 ha488 hsimple heven hodd hsource horder
    hwitness h257 h65537 h641 h64 hprop257 hprop65537 hprop641 h5 h7 h5source
  have hup := hu n hn S hS hcard hnad h3 ha8 ha488 hsimple heven hodd hsource horder
    hwitness h257 h65537 h641 h64 hprop257 hprop65537 hprop641 h5 h7 h5source
  exact False.elim ((Nat.not_le_of_lt hlu) (hlo.trans hup))

/-- A live lower card bound of 26 and a live upper card bound of 7 give H3 with witness zero. -/
theorem h3_of_card_bounds {IsUnitaryPerfect : ℕ → Prop}
    (hl : OnLiveH3 IsUnitaryPerfect (fun _ S => 26 ≤ S.card))
    (hu : OnLiveH3 IsUnitaryPerfect (fun _ S => S.card ≤ 7)) :
    H3 IsUnitaryPerfect :=
  ⟨0, onLiveH3_of_card_bounds (by decide : 7 < 26) hl hu⟩

#print axioms not_admissible_of_five_mem
#print axioms onLiveH3_of_card_bounds
#print axioms h3_of_card_bounds

end Erdos1052H3CardinalityInterface
