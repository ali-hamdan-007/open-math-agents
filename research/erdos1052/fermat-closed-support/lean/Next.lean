import Mathlib.Data.Nat.Factorization.Basic

open scoped BigOperators

namespace FermatEnum

/-- Known primes whose unique incoming payments have not been used. -/
def holes (K : Finset ℕ) : Finset ℕ :=
  K.filter (fun p => ∀ q ∈ K, ¬p ∣ q + 1)

/-- The ordinary odd factors of a successor. -/
def ordinaryFactors (m : ℕ) : Finset ℕ := (m.primeFactors.erase 2).erase 3

theorem mem_ordinaryFactors {m p : ℕ} :
    p ∈ ordinaryFactors m ↔ p.Prime ∧ p ∣ m ∧ m ≠ 0 ∧ p ≠ 2 ∧ p ≠ 3 := by
  simp only [ordinaryFactors, Finset.mem_erase, Nat.mem_primeFactors]
  tauto

private theorem ordinary_factor_lt {p n : ℕ} (hpp : p.Prime) (hp2 : p ≠ 2)
    (hnp : n.Prime) (hn2 : n ≠ 2) (hpd : p ∣ n + 1) : p < n := by
  have hpodd := hpp.eq_two_or_odd.resolve_left hp2
  have hnodd := hnp.eq_two_or_odd.resolve_left hn2
  have hpbound := Nat.le_of_dvd (Nat.succ_pos n) hpd
  have hnlen := hnp.two_le
  have hpne : p ≠ n := by
    intro he
    have hn1 : n ∣ 1 := (Nat.dvd_add_right (dvd_refl n)).mp (he ▸ hpd)
    exact hnp.ne_one (Nat.dvd_one.mp hn1)
  omega

private theorem factorizationSplit {m : ℕ} (hm : m ≠ 0)
    (hsq : ∀ p ∈ ordinaryFactors m, ¬p * p ∣ m) :
    m = 2 ^ m.factorization 2 * 3 ^ m.factorization 3 *
      ∏ p ∈ ordinaryFactors m, p := by
  classical
  let power : ℕ → ℕ := fun p => p ^ m.factorization p
  have hsub : m.primeFactors ⊆ insert 2 (insert 3 (ordinaryFactors m)) := by
    intro p hp
    by_cases hp2 : p = 2
    · simp [hp2]
    by_cases hp3 : p = 3
    · simp [hp3]
    simp [ordinaryFactors, hp, hp2, hp3]
  have hprod : (∏ p ∈ m.primeFactors, power p) =
      ∏ p ∈ insert 2 (insert 3 (ordinaryFactors m)), power p := by
    apply Finset.prod_subset hsub
    intro p _ hp
    have hpzero : m.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact hp
    simp [power, hpzero]
  have h2 : 2 ∉ insert 3 (ordinaryFactors m) := by simp [ordinaryFactors]
  have h3 : 3 ∉ ordinaryFactors m := by simp [ordinaryFactors]
  calc
    m = ∏ p ∈ m.primeFactors, power p := Nat.prod_primeFactors_pow_factorization hm
    _ = ∏ p ∈ insert 2 (insert 3 (ordinaryFactors m)), power p := hprod
    _ = 2 ^ m.factorization 2 * 3 ^ m.factorization 3 *
        ∏ p ∈ ordinaryFactors m, p := by
      rw [Finset.prod_insert h2, Finset.prod_insert h3, ← mul_assoc]
      change _ * _ * (∏ p ∈ ordinaryFactors m, power p) = _
      congr 1
      apply Finset.prod_congr rfl
      intro p hp
      obtain ⟨hpp, hd, _, _, _⟩ := mem_ordinaryFactors.mp hp
      have hp0 := hpp.factorization_pos_of_dvd hm hd
      have hp2 : ¬2 ≤ m.factorization p := fun hv =>
        hsq p hp (by simpa only [pow_two] using (hpp.pow_dvd_iff_le_factorization hm).mpr hv)
      have hp1 : m.factorization p = 1 := by omega
      simp [power, hp1]

/-- A successor with zero ternary cost has residue two, as required by the
enumerator's exponent-parity filter. -/
theorem successor_mod_three_of_cost_zero {n : ℕ} (hn : n.Prime) (hn3 : n ≠ 3)
    (hzero : (n + 1).factorization 3 = 0) : (n + 1) % 3 = 2 := by
  have hn_not_dvd : ¬3 ∣ n := fun h =>
    hn3 ((hn.dvd_iff_eq (by decide : 3 ≠ 1)).mp h)
  have hsucc_not_dvd : ¬3 ∣ n + 1 := fun h =>
    (Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero n) h).ne' hzero
  omega

/-- An unknown prime whose ordinary factors are all known has the same shape
as a first candidate. This also applies to the bottom of each remaining chain. -/
theorem unknown_shape_of_children_known (S K : Finset ℕ) (n budget : ℕ)
    (hK : K ⊆ S) (hn : n ∈ S) (hnK : n ∉ K)
    (hchildren : ordinaryFactors (n + 1) ⊆ K)
    (hprime : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (huniq : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ S, ∀ q' ∈ S,
      p ∣ q + 1 → p ∣ q' + 1 → q = q')
    (hsq : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ S, ¬p * p ∣ q + 1)
    (hcost : (∑ q ∈ S, (q + 1).factorization 3) ≤ budget) :
    let a := (n + 1).factorization 2
    let b := (n + 1).factorization 3
    let U := ordinaryFactors (n + 1)
    1 ≤ a ∧ b ≤ budget - (∑ q ∈ K, (q + 1).factorization 3) ∧ U ⊆ holes K ∧
      n + 1 = 2 ^ a * 3 ^ b * ∏ p ∈ U, p := by
  classical
  dsimp only
  obtain ⟨hnp, hn2, _⟩ := hprime n hn
  have hn0 : n + 1 ≠ 0 := Nat.succ_ne_zero _
  refine ⟨?_, ?_, ?_, factorizationSplit hn0 ?_⟩
  · have hEven : 2 ∣ n + 1 := by
      have hnodd := hnp.eq_two_or_odd.resolve_left hn2
      omega
    exact Nat.prime_two.factorization_pos_of_dvd hn0 hEven
  · have hsd : n ∈ S \ K := Finset.mem_sdiff.mpr ⟨hn, hnK⟩
    have hle : (n + 1).factorization 3 ≤ ∑ q ∈ S \ K, (q + 1).factorization 3 :=
      Finset.single_le_sum (fun q _ => Nat.zero_le ((q+1).factorization 3)) hsd
    have heq := Finset.sum_sdiff (f := fun q => (q + 1).factorization 3) hK
    omega
  · intro p hp
    obtain ⟨hpp, hpd, _, hp2, hp3⟩ := mem_ordinaryFactors.mp hp
    have hpK := hchildren hp
    unfold holes
    exact Finset.mem_filter.mpr ⟨hpK, fun q hq hd =>
      hnK ((huniq p hpp hp2 hp3 q (hK hq) n hn hd hpd) ▸ hq)⟩
  · intro p hp
    obtain ⟨hpp, _, _, hp2, hp3⟩ := mem_ordinaryFactors.mp hp
    exact hsq p hpp hp2 hp3 n hn

/-- The first unknown successor has a squarefree product of available ordinary
factors, and its ternary cost fits the budget after the known support. -/
theorem least_unknown_shape (S K : Finset ℕ) (n budget : ℕ)
    (hK : K ⊆ S) (hn : n ∈ S) (hnK : n ∉ K)
    (hmin : ∀ p ∈ S, p < n → p ∈ K)
    (hprime : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (hclosed : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ S, p ∣ q + 1 → p ∈ S)
    (huniq : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ S, ∀ q' ∈ S,
      p ∣ q + 1 → p ∣ q' + 1 → q = q')
    (hsq : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ S, ¬p * p ∣ q + 1)
    (hcost : (∑ q ∈ S, (q + 1).factorization 3) ≤ budget) :
    let a := (n + 1).factorization 2
    let b := (n + 1).factorization 3
    let U := ordinaryFactors (n + 1)
    1 ≤ a ∧ b ≤ budget - (∑ q ∈ K, (q + 1).factorization 3) ∧ U ⊆ holes K ∧
      n + 1 = 2 ^ a * 3 ^ b * ∏ p ∈ U, p := by
  apply unknown_shape_of_children_known S K n budget hK hn hnK ?_ hprime huniq hsq hcost
  intro p hp
  obtain ⟨hpp, hpd, _, hp2, hp3⟩ := mem_ordinaryFactors.mp hp
  have hpS := hclosed p hpp hp2 hp3 n hn hpd
  have hnp := hprime n hn
  exact hmin p hpS (ordinary_factor_lt hpp hp2 hnp.1 hnp.2.1 hpd)

end FermatEnum
