import OMAReductions.R_Erdos647_erdos_647_R1

/-!
# Erdős 647, step R1.H1: `τ(m) ^ 6 ≤ 139 ^ 6 * m`

Write `m = ∏ p ^ aₚ`, so `τ(m) = ∏ (aₚ + 1)`. For each prime `p` there is a constant `w p` with
`(a + 1) ^ 6 ≤ w p * p ^ a` for every `a`:

* `w 2 = 9⁶ / 2⁸`, `w 3 = 5⁶ / 3⁴`, `w 5 = 4⁶ / 5³`, `w 7 = 3⁶ / 7²`, `w 11 = 3⁶ / 11²`
  (the exact maximum of `(a + 1) ^ 6 / p ^ a`, reached at `a = 8, 4, 3, 2, 2`);
* `w p = 2⁶ / p` for the primes `13 ≤ p ≤ 61` (maximum at `a = 1`);
* `w p = 1` for `p ≥ 64`, since then `(a + 1) ^ 6 ≤ 64 ^ a ≤ p ^ a`.

Each bound is checked directly for small `a`; beyond a threshold `K` the ratio
`((a + 2) / (a + 1)) ^ 6` is at most `p`, so the bound propagates by induction. Multiplying over the
prime factors of `m` gives `τ(m) ^ 6 ≤ (∏ w p) * m`, and the product of all eighteen constants is about
`138.31 ^ 6 < 139 ^ 6`.
-/

namespace OMA.Erdos647H1

open ArithmeticFunction

/-- Above the threshold `K`, one more factor of `p` pays for raising `a + 1` to `a + 2`. -/
theorem step_up (p N D K a : ℕ) (hK : K ≤ a) (hr : (K + 2) ^ 6 ≤ p * (K + 1) ^ 6)
    (h : (a + 1) ^ 6 * D ≤ N * p ^ a) : (a + 1 + 1) ^ 6 * D ≤ N * p ^ (a + 1) := by
  have h1 : (a + 2) * (K + 1) ≤ (K + 2) * (a + 1) := by nlinarith
  have h2 : (a + 2) ^ 6 * (K + 1) ^ 6 ≤ (K + 2) ^ 6 * (a + 1) ^ 6 := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left h1 6
  have h3 : (a + 2) ^ 6 * (K + 1) ^ 6 ≤ p * (a + 1) ^ 6 * (K + 1) ^ 6 := by
    calc (a + 2) ^ 6 * (K + 1) ^ 6 ≤ (K + 2) ^ 6 * (a + 1) ^ 6 := h2
      _ ≤ p * (K + 1) ^ 6 * (a + 1) ^ 6 := Nat.mul_le_mul_right _ hr
      _ = p * (a + 1) ^ 6 * (K + 1) ^ 6 := by ring
  have h4 : (a + 2) ^ 6 ≤ p * (a + 1) ^ 6 := Nat.le_of_mul_le_mul_right h3 (by positivity)
  calc (a + 1 + 1) ^ 6 * D = (a + 2) ^ 6 * D := by ring
    _ ≤ p * (a + 1) ^ 6 * D := Nat.mul_le_mul_right _ h4
    _ = p * ((a + 1) ^ 6 * D) := by ring
    _ ≤ p * (N * p ^ a) := Nat.mul_le_mul_left _ h
    _ = N * p ^ (a + 1) := by ring

/-- The bound for every exponent, from the cases `a ≤ K` and the growth condition at `K`. -/
theorem all_exp (p N D K : ℕ) (hr : (K + 2) ^ 6 ≤ p * (K + 1) ^ 6)
    (hbase : ∀ a ≤ K, (a + 1) ^ 6 * D ≤ N * p ^ a) : ∀ a, (a + 1) ^ 6 * D ≤ N * p ^ a := by
  intro a
  induction a with
  | zero => exact hbase 0 (Nat.zero_le _)
  | succ b ih =>
    by_cases hb : b + 1 ≤ K
    · exact hbase _ hb
    · exact step_up p N D K b (by omega) hr ih

/-- The constant attached to a prime. -/
def w (p : ℕ) : ℚ :=
  if p = 2 then 531441 / 256 else if p = 3 then 15625 / 81 else if p = 5 then 4096 / 125
  else if p = 7 then 729 / 49 else if p = 11 then 729 / 121 else if p < 64 then 64 / p else 1

/-- Pass from `(a + 1) ^ 6 * D ≤ N * p ^ a` in `ℕ` to `(a + 1) ^ 6 ≤ (N / D) * p ^ a` in `ℚ`. -/
theorem to_rat (p N D a : ℕ) (hD : 0 < D) (h : (a + 1) ^ 6 * D ≤ N * p ^ a) :
    ((a : ℚ) + 1) ^ 6 ≤ ((N : ℚ) / D) * (p : ℚ) ^ a := by
  have hq : (((a + 1) ^ 6 * D : ℕ) : ℚ) ≤ ((N * p ^ a : ℕ) : ℚ) := by exact_mod_cast h
  push_cast at hq
  have hD' : (0 : ℚ) < D := by exact_mod_cast hD
  rw [div_mul_eq_mul_div, le_div_iff₀ hD']
  exact hq

/-- The per-prime bound `(a + 1) ^ 6 ≤ w p * p ^ a`. -/
theorem prime_bound (p : ℕ) (hp : p.Prime) (a : ℕ) :
    ((a : ℚ) + 1) ^ 6 ≤ w p * (p : ℚ) ^ a := by
  by_cases h2 : p = 2
  · subst h2
    have := to_rat 2 531441 256 a (by norm_num)
      (all_exp 2 531441 256 8 (by norm_num) (by intro a ha; interval_cases a <;> norm_num) a)
    simpa [w] using this
  by_cases h3 : p = 3
  · subst h3
    have := to_rat 3 15625 81 a (by norm_num)
      (all_exp 3 15625 81 4 (by norm_num) (by intro a ha; interval_cases a <;> norm_num) a)
    simpa [w] using this
  by_cases h5 : p = 5
  · subst h5
    have := to_rat 5 4096 125 a (by norm_num)
      (all_exp 5 4096 125 3 (by norm_num) (by intro a ha; interval_cases a <;> norm_num) a)
    simpa [w] using this
  by_cases h7 : p = 7
  · subst h7
    have := to_rat 7 729 49 a (by norm_num)
      (all_exp 7 729 49 2 (by norm_num) (by intro a ha; interval_cases a <;> norm_num) a)
    simpa [w] using this
  by_cases h11 : p = 11
  · subst h11
    have := to_rat 11 729 121 a (by norm_num)
      (all_exp 11 729 121 2 (by norm_num) (by intro a ha; interval_cases a <;> norm_num) a)
    simpa [w] using this
  by_cases h64 : p < 64
  · have h13 : 13 ≤ p := by
      by_contra hlt
      push Not at hlt
      interval_cases p <;> simp_all <;> norm_num at hp
    have hb := all_exp p 64 p 1 (by nlinarith)
      (by
        intro a ha
        interval_cases a
        · simp only [zero_add, one_pow, one_mul, pow_zero, mul_one]
          omega
        · simp only [pow_one]
          ring_nf
          exact le_refl _) a
    have := to_rat p 64 p a (by omega) hb
    simpa [w, h2, h3, h5, h7, h11, h64] using this
  · push Not at h64
    have hb := all_exp p 1 1 0 (by norm_num; omega)
      (by intro a ha; interval_cases a; norm_num) a
    have := to_rat p 1 1 a (by norm_num) hb
    simpa [w, h2, h3, h5, h7, h11, show ¬ p < 64 by omega] using this

/-- The primes below `64`. -/
def P63 : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61}

theorem mem_P63 (p : ℕ) (hp : p.Prime) (h : p < 64) : p ∈ P63 := by
  interval_cases p <;> first | decide | (exfalso; norm_num at hp)

theorem w_eq_one (p : ℕ) (hp : p.Prime) (h : p ∉ P63) : w p = 1 := by
  have h64 : ¬ p < 64 := fun hlt => h (mem_P63 p hp hlt)
  have : p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 7 ∧ p ≠ 11 := by omega
  simp [w, this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2, h64]

theorem one_le_w (p : ℕ) (h : p ∈ P63) : 1 ≤ w p := by
  simp only [P63, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> norm_num [w]

theorem prod_P63 : ∏ p ∈ P63, w p ≤ 139 ^ 6 := by
  simp only [P63]
  norm_num [Finset.prod_insert, w]

/-- The product of the constants over any set of primes is at most `139 ^ 6`. -/
theorem prod_w_le (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) : ∏ p ∈ s, w p ≤ 139 ^ 6 := by
  have hsub : s ∩ P63 ⊆ s := Finset.inter_subset_left
  have e1 : ∏ p ∈ s ∩ P63, w p = ∏ p ∈ s, w p := by
    refine Finset.prod_subset hsub ?_
    intro p hps hpn
    exact w_eq_one p (hs p hps) (fun h => hpn (Finset.mem_inter.mpr ⟨hps, h⟩))
  have hsub2 : s ∩ P63 ⊆ P63 := Finset.inter_subset_right
  have e2 := Finset.prod_sdiff (f := w) hsub2
  have hone : 1 ≤ ∏ p ∈ P63 \ (s ∩ P63), w p :=
    Finset.one_le_prod (fun p hp => one_le_w p (Finset.mem_sdiff.mp hp).1)
  have hnn : 0 ≤ ∏ p ∈ s ∩ P63, w p :=
    Finset.prod_nonneg (fun p hp => le_trans zero_le_one (one_le_w p (Finset.mem_inter.mp hp).2))
  calc ∏ p ∈ s, w p = ∏ p ∈ s ∩ P63, w p := e1.symm
    _ ≤ (∏ p ∈ P63 \ (s ∩ P63), w p) * ∏ p ∈ s ∩ P63, w p := le_mul_of_one_le_left hnn hone
    _ = ∏ p ∈ P63, w p := e2
    _ ≤ 139 ^ 6 := prod_P63

theorem main (m : ℕ) : (ArithmeticFunction.sigma 0 m) ^ 6 ≤ 139 ^ 6 * m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm0 : m ≠ 0 := hm.ne'
  have hcard : ArithmeticFunction.sigma 0 m = ∏ p ∈ m.primeFactors, (m.factorization p + 1) := by
    rw [sigma_zero_apply, Nat.card_divisors hm0]
  have hm_eq : (m : ℚ) = ∏ p ∈ m.primeFactors, (p : ℚ) ^ (m.factorization p) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
    rw [Finsupp.prod, Nat.support_factorization]
    push_cast
    rfl
  have key : ((ArithmeticFunction.sigma 0 m : ℕ) : ℚ) ^ 6 ≤ 139 ^ 6 * (m : ℚ) := by
    rw [hcard]
    push_cast
    rw [← Finset.prod_pow]
    calc ∏ p ∈ m.primeFactors, ((m.factorization p : ℚ) + 1) ^ 6
        ≤ ∏ p ∈ m.primeFactors, (w p * (p : ℚ) ^ (m.factorization p)) := by
          apply Finset.prod_le_prod
          · intro p _
            positivity
          · intro p hp
            exact prime_bound p (Nat.prime_of_mem_primeFactors hp) _
      _ = (∏ p ∈ m.primeFactors, w p) * ∏ p ∈ m.primeFactors, (p : ℚ) ^ (m.factorization p) :=
          Finset.prod_mul_distrib
      _ = (∏ p ∈ m.primeFactors, w p) * (m : ℚ) := by rw [← hm_eq]
      _ ≤ 139 ^ 6 * (m : ℚ) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact prod_w_le _ (fun p hp => Nat.prime_of_mem_primeFactors hp)
  exact_mod_cast key

end OMA.Erdos647H1

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R1.H1 := fun m => OMA.Erdos647H1.main m
