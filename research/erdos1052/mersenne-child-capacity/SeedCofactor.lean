import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.ModEq

namespace Erdos1052MersenneCapacity

private theorem pow_modEq_reduce {a r q : ℕ} (hq : q + 1 = 2 ^ r) :
    2 ^ a ≡ 2 ^ (a % r) [MOD q] := by
  have hbase : 2 ^ r ≡ 1 [MOD q] := by
    rw [← hq]
    exact ((Nat.modEq_iff_dvd' (show 1 ≤ q + 1 by omega)).2 (by simp)).symm
  have hbase' : (2 ^ r) ^ (a / r) ≡ 1 [MOD q] := by
    simpa using hbase.pow (a / r)
  calc
    2 ^ a = 2 ^ (a % r) * (2 ^ r) ^ (a / r) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ 2 ^ (a % r) * 1 [MOD q] := hbase'.mul_left _
    _ = 2 ^ (a % r) := Nat.mul_one _

/-- An even additive complement to a power of two modulo a Mersenne
number is at least the Mersenne number minus one. -/
theorem le_even_complement_add_one {a r q B : ℕ}
    (hr : 2 ≤ r) (hq : q + 1 = 2 ^ r) (hB : 2 ∣ B)
    (h : q ∣ 2 ^ a + B) : q ≤ B + 1 := by
  have hr0 : 0 < r := by omega
  have hre : r - 1 + 1 = r := by omega
  have htwo : 2 * 2 ^ (r - 1) = q + 1 := by
    rw [Nat.mul_comm, ← pow_succ, hre, ← hq]
  have hfour : 2 ^ 2 ≤ (2 : ℕ) ^ r := Nat.pow_le_pow_right (by decide) hr
  have hsmall : 2 ^ (a % r) ≤ (2 : ℕ) ^ (r - 1) :=
    Nat.pow_le_pow_right (by decide) (by have := Nat.mod_lt a hr0; omega)
  have hpos : 0 < (2 : ℕ) ^ (a % r) := Nat.pow_pos (by decide)
  have hmod : 2 ^ (a % r) + B ≡ 0 [MOD q] :=
    ((pow_modEq_reduce hq).symm.add_right B).trans (Nat.modEq_zero_iff_dvd.mpr h)
  by_contra! hlarge
  have he := Nat.eq_of_dvd_of_lt_two_mul (by omega) (Nat.modEq_zero_iff_dvd.mp hmod)
    (by omega)
  by_cases hrem : a % r = 0
  · simp [hrem] at he
    omega
  · have hd := dvd_pow_self (2 : ℕ) hrem
    omega

/-- A child of a seed divisor is at most the cofactor of that divisor plus two. -/
theorem direct_seed_cofactor {a r q p D : ℕ}
    (ha : 0 < a) (hp2 : 2 ∣ 1 + p) (hr : 2 ≤ r) (hq : q + 1 = 2 ^ r)
    (hchild : q ∣ 1 + p) (hseed : D * p = 2 ^ a + 1) :
    q ≤ D + 2 := by
  have hd := dvd_mul_of_dvd_right hchild D
  have he : D * (1 + p) = 2 ^ a + (D + 1) := by rw [Nat.mul_add, hseed]; omega
  rw [he] at hd
  have ha2 := dvd_pow_self (2 : ℕ) ha.ne'
  have hd2 := dvd_mul_of_dvd_right hp2 D
  rw [he] at hd2
  exact le_even_complement_add_one hr hq (by omega) hd

/-- A larger ancestor has a positive affine representation in its original
descendant. The translation is smaller than the coefficient. -/
theorem exists_affine_source {S : Finset ℕ} {seed core p : ℕ}
    (hp : p ∈ S)
    (hsrc : ∀ t ∈ S, t ∣ seed ∨ t ∣ core ∨ ∃ w ∈ S, t < w ∧ t ∣ 1 + w) :
    ∃ t ∈ S, ∃ M J : ℕ, J < M ∧ t + J = M * p ∧ (t ∣ seed ∨ t ∣ core) := by
  classical
  let A := S.filter (fun t => ∃ M J : ℕ, J < M ∧ t + J = M * p)
  have hpA : p ∈ A := Finset.mem_filter.mpr ⟨hp, 1, 0, by omega, by simp⟩
  have hA : A.Nonempty := ⟨p, hpA⟩
  let t := A.max' hA
  have ht : t ∈ A := A.max'_mem hA
  obtain ⟨htS, M, J, hJM, hrel⟩ := Finset.mem_filter.mp ht
  refine ⟨t, htS, M, J, hJM, hrel, ?_⟩
  rcases hsrc t htS with hseed | hcore | ⟨w, hwS, htw, hd⟩
  · exact Or.inl hseed
  · exact Or.inr hcore
  · exfalso
    obtain ⟨m, hm⟩ := hd
    have hm' : 2 ≤ m := by
      cases m with
      | zero => simp at hm
      | succ m =>
        cases m with
        | zero => simp at hm; omega
        | succ m => omega
    have hwA : w ∈ A := by
      apply Finset.mem_filter.mpr
      refine ⟨hwS, m * M, m * J + 1, ?_, ?_⟩
      · have hJM' : J + 1 ≤ M := by omega
        calc
          m * J + 1 < m * (J + 1) := by rw [Nat.mul_add]; simp; omega
          _ ≤ m * M := Nat.mul_le_mul_left _ hJM'
      · calc
          w + (m * J + 1) = (1 + w) + m * J := by omega
          _ = m * (t + J) := by rw [hm, Nat.mul_add, Nat.mul_comm t m]
          _ = (m * M) * p := by rw [hrel, Nat.mul_assoc]
    exact (not_le_of_gt htw) (A.le_max' w hwA)

/-- For a seed descendant, the product of its size and that of a Mersenne
child is controlled by the seed. A fixed-core descendant is already small. -/
theorem source_cofactor_bound {S : Finset ℕ} {a core p q r : ℕ}
    (ha : 0 < a) (hcore : 0 < core) (hpS : p ∈ S) (hp : 1 < p) (hp2 : 2 ∣ 1 + p)
    (hr : 2 ≤ r) (hq : q + 1 = 2 ^ r) (hchild : q ∣ 1 + p)
    (hsrc : ∀ t ∈ S,
      t ∣ 2 ^ a + 1 ∨ t ∣ core ∨ ∃ w ∈ S, t < w ∧ t ∣ 1 + w) :
    p ≤ core ∨ q ≤ 2 * ((2 ^ a + 1) / (p - 1)) + 1 := by
  obtain ⟨t, -, M, J, hJM, hrel, hsource⟩ := exists_affine_source hpS hsrc
  have htp : p ≤ t := by
    have hm : 1 ≤ M := by omega
    have hJ : J ≤ M := by omega
    have hM : p - 1 ≤ M * (p - 1) := by
      simpa using Nat.mul_le_mul_right (p - 1) hm
    have he : M * p = M * (p - 1) + M := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega]
      simp [Nat.mul_add]
    omega
  rcases hsource with hseed | hcoreDiv
  · right
    obtain ⟨D, hd⟩ := hseed
    have hd' : D * t = 2 ^ a + 1 := by simpa [Nat.mul_comm] using hd.symm
    have hcast : D * M * (1 + p) =
        2 ^ a + (1 + D * (M + J)) := by
      calc
        D * M * (1 + p) = D * M + D * (M * p) := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
        _ = 2 ^ a + (1 + D * (M + J)) := by rw [← hrel, Nat.mul_add, hd', Nat.mul_add]; omega
    have hdiv := dvd_mul_of_dvd_right hchild (D * M)
    rw [hcast] at hdiv
    have ha2 := dvd_pow_self (2 : ℕ) ha.ne'
    have hdiv2 := dvd_mul_of_dvd_right hp2 (D * M)
    rw [hcast] at hdiv2
    have hle := le_even_complement_add_one hr hq (by omega) hdiv
    have hD : 0 < D := by
      cases D <;> simp_all
    have hwork : D * (M + J) < 2 * (D * M) := by
      calc
        D * (M + J) < D * (M + M) := Nat.mul_lt_mul_of_pos_left (by omega) hD
        _ = 2 * (D * M) := by rw [Nat.mul_add, two_mul]
    have hmul : D * M * (p - 1) ≤ 2 ^ a + 1 := by
      rw [Nat.mul_assoc, ← hd']
      apply Nat.mul_le_mul_left
      have he : M * p = M * (p - 1) + M := by
        conv_lhs => rw [show p = (p - 1) + 1 by omega]
        simp [Nat.mul_add]
      omega
    have hquot : D * M ≤ (2 ^ a + 1) / (p - 1) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr hmul
    omega
  · exact Or.inl (htp.trans (Nat.le_of_dvd hcore hcoreDiv))

end Erdos1052MersenneCapacity

#print axioms Erdos1052MersenneCapacity.direct_seed_cofactor
#print axioms Erdos1052MersenneCapacity.source_cofactor_bound
