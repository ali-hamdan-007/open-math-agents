import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Positivity

/-!
The dyadic valuation of the unitary product identity splits between simple and
repeated odd primes. This supplies the structural part of the H3 bound on `padicValNat 2 n`.
-/

namespace Erdos1052H3DyadicBalance

open scoped BigOperators

/-- The odd prime factors outside the repeated support. -/
def simpleOddPrimes (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  n.primeFactors.erase 2 \ S

/-- The total dyadic contribution of the simple odd components. -/
def simpleBudget (n : ℕ) (S : Finset ℕ) : ℕ :=
  ∑ p ∈ simpleOddPrimes n S, padicValNat 2 (p + 1)

private theorem repeated_subset {n : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) :
    S ⊆ n.primeFactors.erase 2 := by
  intro p hp
  obtain ⟨hpp, hp2, hpd⟩ := (hS p).mp hp
  exact Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr
    ⟨hpp, (dvd_pow_self p (by decide)).trans hpd, hn⟩⟩

private theorem simple_exponent {n p : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hp : p ∈ simpleOddPrimes n S) : n.factorization p = 1 := by
  obtain ⟨hpodd, hpS⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hpodd
  have hpp := Nat.prime_of_mem_primeFactors hpf
  have hpos := hpp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hpf)
  have hlt : ¬ 2 ≤ n.factorization p := fun he =>
    hpS ((hS p).mpr ⟨hpp, hp2, (hpp.pow_dvd_iff_le_factorization hn).mpr he⟩)
  omega

/-- Exact dyadic valuation of the unitary balance, split by odd-prime exponent. -/
theorem valuation_identity {n : ℕ} {S : Finset ℕ} (hn : n ≠ 0) (h2 : 2 ∣ n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hbalance : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    padicValNat 2 n + 1 = simpleBudget n S +
      ∑ p ∈ S, padicValNat 2 (1 + p ^ n.factorization p) := by
  have hp2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn⟩
  have he2 := Nat.prime_two.factorization_pos_of_dvd hn h2
  have hzero : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have hpow := dvd_pow_self 2 (by omega : n.factorization 2 ≠ 0)
    have hone := (Nat.dvd_add_left hpow).mp hd
    exact (by decide : ¬ (2 : ℕ) ∣ 1) hone
  have hval := congrArg (fun m : ℕ => m.factorization 2) hbalance
  change (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
    (2 * n).factorization 2 at hval
  rw [Nat.factorization_prod_apply (fun _ _ => by positivity),
    Nat.factorization_mul (by decide : 2 ≠ 0) hn, Finsupp.add_apply,
    Nat.prime_two.factorization_self, ← Finset.add_sum_erase _ _ hp2, hzero, zero_add] at hval
  have hs := repeated_subset hn hS
  have hsplit :
      (∑ p ∈ simpleOddPrimes n S, (1 + p ^ n.factorization p).factorization 2) +
        (∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2) =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 :=
    Finset.sum_sdiff hs
  have hsimple :
      (∑ p ∈ simpleOddPrimes n S, (1 + p ^ n.factorization p).factorization 2) =
      ∑ p ∈ simpleOddPrimes n S, (p + 1).factorization 2 := by
    refine Finset.sum_congr rfl ?_
    intro p hp
    rw [simple_exponent hn hS hp, pow_one, Nat.add_comm]
  rw [hsimple] at hsplit
  simp only [simpleBudget, ← Nat.factorization_def _ Nat.prime_two]
  rw [Nat.add_comm (n.factorization 2) 1, ← hval, ← hsplit]

/-- Every repeated odd component consumes at least one unit of the dyadic budget. -/
theorem simpleBudget_add_card_le {n : ℕ} {S : Finset ℕ} (hn : n ≠ 0) (h2 : 2 ∣ n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hbalance : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    simpleBudget n S + S.card ≤ padicValNat 2 n + 1 := by
  rw [valuation_identity hn h2 hS hbalance]
  apply Nat.add_le_add_left
  calc
    S.card = ∑ p ∈ S, 1 := by simp
    _ ≤ ∑ p ∈ S, padicValNat 2 (1 + p ^ n.factorization p) := by
      refine Finset.sum_le_sum ?_
      intro p hp
      obtain ⟨hpp, hp2, _⟩ := (hS p).mp hp
      have hodd := (hpp.odd_of_ne_two hp2).pow (n := n.factorization p)
      have hdiv : 2 ∣ 1 + p ^ n.factorization p :=
        even_iff_two_dvd.mp (by simpa [Nat.add_comm] using hodd.add_one)
      rw [← Nat.factorization_def _ Nat.prime_two]
      exact Nat.prime_two.factorization_pos_of_dvd (by positivity) hdiv

/-- The arithmetical bound already needs only 26 repeated odd primes. -/
theorem lower_bound_from_budgets {a T s : ℕ} (hbudget : T + s ≤ a + 1)
    (hs : 26 ≤ s) (hT : 2457 ≤ T) (ha : a % 8 = 0) : 2488 ≤ a := by
  omega

/-- The two cardinality and dyadic-budget estimates give the same bound for a unitary product. -/
theorem lower_bound_from_balance {n : ℕ} {S : Finset ℕ} (hn : n ≠ 0) (h2 : 2 ∣ n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hbalance : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (hs : 26 ≤ S.card) (hT : 2457 ≤ simpleBudget n S)
    (ha : padicValNat 2 n % 8 = 0) : 2488 ≤ padicValNat 2 n :=
  lower_bound_from_budgets (simpleBudget_add_card_le hn h2 hS hbalance) hs hT ha

end Erdos1052H3DyadicBalance

#print axioms Erdos1052H3DyadicBalance.valuation_identity
#print axioms Erdos1052H3DyadicBalance.simpleBudget_add_card_le
#print axioms Erdos1052H3DyadicBalance.lower_bound_from_budgets
#print axioms Erdos1052H3DyadicBalance.lower_bound_from_balance
