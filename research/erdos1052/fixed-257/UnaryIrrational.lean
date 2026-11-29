import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Field.ZMod
import Mathlib.Dynamics.PeriodicPts.Lemmas

namespace UnitaryPrimeChain

/-- A strictly increasing sequence of primes cannot follow a fixed invertible
affine map modulo its first prime. Apply to the vertices at block boundaries
of an eventually periodic sequence of unary shift exponents. -/
theorem no_affine_prime_tail (q : ℕ → ℕ) (hp : ∀ j, (q j).Prime)
    (hg : StrictMono q) (A C : ZMod (q 0)) (hA : A ≠ 0)
    (hs : ∀ j, (q (j+1) : ZMod (q 0)) = A * (q j : ZMod (q 0)) - C) : False := by
  have : Fact (q 0).Prime := ⟨hp 0⟩
  let f : ZMod (q 0) → ZMod (q 0) := fun x => A*x-C
  have hi : Function.Injective f := by
    intro x y h
    exact mul_left_cancel₀ hA (sub_left_inj.mp h)
  let t := (Fintype.card (ZMod (q 0))).factorial
  have hret : f^[t] (0 : ZMod (q 0)) = 0 :=
    congrFun (Function.injective_iff_iterate_factorial_card_eq_id.mp hi) 0
  have heq (n : ℕ) : (q n : ZMod (q 0)) = f^[n] 0 := by
    induction n with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', hs, ih]
  have hv : q 0 ∣ q t := (ZMod.natCast_eq_zero_iff ..).mp ((heq t).trans hret)
  have hsame := (Nat.prime_dvd_prime_iff_eq (hp 0) (hp t)).mp hv
  exact (hg (Nat.factorial_pos (Fintype.card (ZMod (q 0))))).ne hsame


/-- No increasing chain of odd primes can have periodic unary shift exponents. -/
theorem no_periodic_unary_prime_chain (q : ℕ → ℕ) (hp : ∀ j, (q j).Prime)
    (hodd : 2 < q 0) (hg : StrictMono q) (t : ℕ) [NeZero t]
    (u : ZMod t → ℕ) (hs : ∀ j, q (j+1)+1 = 2^(u j) * q j) : False := by
  have : Fact (q 0).Prime := ⟨hp 0⟩
  have h2 : (2 : ZMod (q 0)) ≠ 0 := by
    intro h
    have ht : q 0 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (q 0)).mp (by simpa using h)
    exact (Nat.not_le_of_gt hodd) (Nat.le_of_dvd (by decide) ht)
  let f : ZMod t × ZMod (q 0) → ZMod t × ZMod (q 0) :=
    fun v => (v.1+1, 2^(u v.1)*v.2-1)
  have hi : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    obtain ⟨hij,hxy⟩ := Prod.mk.inj h
    obtain rfl : i = j := add_right_cancel hij
    exact Prod.ext rfl (mul_left_cancel₀ (pow_ne_zero _ h2) (sub_left_inj.mp hxy))
  let s := (Fintype.card (ZMod t × ZMod (q 0))).factorial
  have hret : f^[s] (0,0) = (0,0) :=
    congrFun (Function.injective_iff_iterate_factorial_card_eq_id.mp hi) (0,0)
  have hstate (j : ℕ) :
      ((j : ZMod t),(q j : ZMod (q 0))) = f^[j] (0,0) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ← ih]
      apply Prod.ext
      · simp [f]
      · have hn := congrArg (fun k : ℕ => (k : ZMod (q 0))) (hs j)
        push_cast at hn
        exact eq_sub_of_add_eq hn
  have hz : (q s : ZMod (q 0)) = 0 := congrArg Prod.snd ((hstate s).trans hret)
  have hd := (ZMod.natCast_eq_zero_iff ..).mp hz
  exact (hg (Nat.factorial_pos _)).ne ((Nat.prime_dvd_prime_iff_eq (hp 0) (hp s)).mp hd)


/-- The reciprocal of the unary chain's Euler product is determined by a
binary sum whose occupied digit positions are the partial exponent sums. -/
theorem unary_chain_finite_identity (q u : ℕ → ℕ) (hp : ∀ i, 0 < q i)
    (hs : ∀ i, q (i+1) + 1 = 2^(u i) * q i) (j : ℕ) :
    let S := fun i => ∑ k ∈ Finset.range i, u k
    (∏ i ∈ Finset.range j, (1+(q (i+1) : ℚ)⁻¹)) *
      ((q 0 : ℚ) - ∑ i ∈ Finset.range j, ((2 : ℚ)^(S (i+1)))⁻¹) = (q 0 : ℚ) := by
  let S := fun i => ∑ k ∈ Finset.range i, u k
  have scale (i : ℕ) : (2 : ℚ)^(S (i+1)) = 2^(S i)*2^(u i) := by
    simp [S, Finset.sum_range_succ, pow_add]
  have hstep (i : ℕ) : (q (i+1) : ℚ) + 1 = (2:ℚ)^(u i) * q i := by
    exact_mod_cast hs i
  have diff (n : ℕ) :
      (q 0 : ℚ) - ∑ i ∈ Finset.range n, ((2 : ℚ)^(S (i+1)))⁻¹ =
        q n/(2 : ℚ)^(S n) := by
    induction n with
    | zero => simp [S]
    | succ i ih =>
      rw [Finset.sum_range_succ, ← sub_sub, ih, scale]
      field_simp
      nlinarith [hstep i]
  change _ * ((q 0 : ℚ) - ∑ i ∈ Finset.range j, ((2 : ℚ)^(S (i+1)))⁻¹) = _
  rw [diff]
  induction j with
  | zero => simp [S]
  | succ i ih =>
    rw [Finset.prod_range_succ, scale]
    have hn : (q (i+1) : ℚ) ≠ 0 := by exact_mod_cast (hp (i+1)).ne'
    calc
      _ = (∏ k ∈ Finset.range i, (1+(q (k+1) : ℚ)⁻¹)) * (q i / (2:ℚ)^(S i)) := by
        field_simp
        rw [hstep i]
      _ = _ := ih

/-- The dyadic remainder implied by a rational limit cannot stay in the
interval from one to its denominator on an infinite unary prime tail. -/
theorem no_bounded_unary_remainder (q u r : ℕ → ℕ) (C : ℕ)
    (hp : ∀ j, (q j).Prime) (hodd : 2 < q 0) (hg : StrictMono q)
    (hs : ∀ j, q (j+1)+1 = 2^(u j) * q j)
    (hlo : ∀ j, 0 < r j) (hhi : ∀ j, r j ≤ C)
    (hr : ∀ j, r (j+1)+C = 2^(u j)*r j) : False := by
  have not_lt {i j : ℕ} (he : r i = r j) (hlt : u i < u j) : False := by
    have hpow : 2*2^(u i) ≤ (2:ℕ)^(u j) := by
      rw [mul_comm, ← pow_succ]
      exact Nat.pow_le_pow_right (by decide) hlt
    have hd := Nat.mul_le_mul_right (r j) hpow
    rw [← he, mul_assoc, ← hr i, he, ← hr j] at hd
    have := hlo (i+1)
    have := hhi (j+1)
    omega
  have letter {i j : ℕ} (he : r i = r j) : u i = u j := by
    rcases lt_trichotomy (u i) (u j) with hl|h|hl
    · exact (not_lt he hl).elim
    · exact h
    · exact (not_lt he.symm hl).elim
  let state (i : ℕ) : Fin (C+1) := ⟨r i,Nat.lt_succ_of_le (hhi i)⟩
  have hrep : ∃ m n, state m = state n ∧ m ≠ n := by
    simpa [Function.Injective] using not_injective_infinite_finite state
  obtain ⟨m,n,hv,hn⟩ := hrep
  have hswap : ∃ i j, i < j ∧ r i = r j := by
    rcases lt_or_gt_of_ne hn with h|h
    · exact ⟨m,n,h,congrArg Fin.val hv⟩
    · exact ⟨n,m,h,congrArg Fin.val hv.symm⟩
  obtain ⟨i,j,hij,he⟩ := hswap
  let t := j-i
  have ht : 0 < t := Nat.sub_pos_of_lt hij
  have : NeZero t := ⟨ht.ne'⟩
  have hstay (n : ℕ) : r (i+n) = r (j+n) := by
    induction n with
    | zero => simpa using he
    | succ n ih =>
      have hv : r (i+n+1)+C = r (j+n+1)+C := by
        rw [hr (i+n), hr (j+n), letter ih, ih]
      exact Nat.add_right_cancel hv
  have hperiod : Function.Periodic (fun n => u (i+n)) t := by
    intro n
    change u (i+(n+t)) = u (i+n)
    rw [show i+(n+t)=j+n by dsimp [t]; omega]
    exact (letter (hstay n)).symm
  refine no_periodic_unary_prime_chain (fun n => q (i+n)) (fun n => hp _)
    (hodd.trans_le (hg.monotone (Nat.zero_le _)))
    (fun {_ _} hab => hg (Nat.add_lt_add_left hab i)) t (fun phase => u (i+phase.val)) ?_
  intro n
  rw [ZMod.val_natCast]
  rw [show u (i+n%t) = u (i+n) from hperiod.map_mod_nat n]
  exact hs (i+n)

open Filter Topology

/-- The normalized vertices of an infinite unary odd-prime chain cannot
converge to a nonnegative rational. Here D is its dyadic denominator. -/
theorem no_rational_scaled_limit (q u D : ℕ → ℕ) (A C : ℕ) (hC : 0 < C)
    (hp : ∀ j, (q j).Prime) (hodd : 2 < q 0) (hg : StrictMono q)
    (hu : ∀ j, 0 < u j) (hD : ∀ j, 0 < D j)
    (hs : ∀ j, q (j+1)+1 = 2^(u j) * q j)
    (hd : ∀ j, D (j+1) = 2^(u j)*D j)
    (lim : Tendsto (fun j => (q j : ℝ) / D j) atTop (𝓝 ((A : ℝ) / C))) : False := by
  let x := fun j => (q j : ℝ) / D j
  let y := fun j => ((q j : ℝ)-1) / D j
  have hd' (j : ℕ) : (D (j+1) : ℝ) = (2:ℝ)^(u j)*D j := by exact_mod_cast hd j
  have hs' (j : ℕ) : (q (j+1) : ℝ)+1 = (2:ℝ)^(u j)*q j := by exact_mod_cast hs j
  have hpos (j : ℕ) : (0:ℝ) < D j := by exact_mod_cast hD j
  have xn (j : ℕ) : x (j+1) < x j := by
    dsimp [x]
    rw [hd', mul_comm, div_mul_eq_div_div, div_right_comm]
    apply div_lt_div_iff_of_pos_right (hpos j) |>.mpr
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith [hs' j, mul_comm ((2:ℝ)^(u j)) (q j)]
  have hy : Monotone y := monotone_nat_of_le_succ fun j => by
    dsimp [y]
    rw [hd', mul_comm, div_mul_eq_div_div, div_right_comm]
    apply div_le_div_iff_of_pos_right (hpos j) |>.mpr
    apply (le_div_iff₀ (by positivity)).mpr
    have hz : (2:ℝ) ≤ 2^(u j) := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (hu j) : 2^1 ≤ 2^(u j))
    nlinarith [hs' j]
  have hx := antitone_nat_of_succ_le fun j => (xn j).le
  have hl (j : ℕ) : (A:ℝ)/C < x j := by
    have h : (A:ℝ)/C ≤ x (j+1) := le_of_tendsto lim ((eventually_ge_atTop (j+1)).mono (fun _ hk => hx hk))
    exact h.trans_lt (xn j)
  have hh (j : ℕ) : y j ≤ (A:ℝ)/C := ge_of_tendsto lim ((eventually_ge_atTop j).mono (fun k hk =>
    (hy hk).trans ((div_le_div_iff_of_pos_right (hpos k)).mpr (sub_le_self _ (by norm_num)))))
  have hcr : (0:ℝ) < C := by exact_mod_cast hC
  have lower (j : ℕ) : A*D j < C*q j := by
    have hb := (div_lt_div_iff₀ hcr (hpos j)).mp (hl j)
    exact_mod_cast (show (A:ℝ)*D j < C*q j by linarith [mul_comm (C:ℝ) (q j)])
  have upper (j : ℕ) : C*q j ≤ A*D j+C := by
    have hb := (div_le_div_iff₀ (hpos j) hcr).mp (hh j)
    exact_mod_cast (show (C:ℝ)*q j ≤ A*D j+C by nlinarith)
  let r := fun j => C*q j-A*D j
  have hr (j : ℕ) : r (j+1)+C = 2^(u j)*r j := by
    dsimp [r]
    rw [Nat.mul_sub, hd j]
    have h1 := lower (j+1)
    rw [hd j] at h1
    have h2 := congrArg (C*·) (hs j)
    simp only [Nat.mul_add, Nat.mul_one] at h2
    have h3 := Nat.mul_le_mul_left (2^(u j)) (lower j).le
    simp only [mul_left_comm (2 ^ u j) _] at h2 h3 ⊢
    omega
  exact no_bounded_unary_remainder q u r C hp hodd hg hs
    (fun j => Nat.sub_pos_of_lt (lower j))
    (fun j => by dsimp [r]; have := upper j; omega) hr

/-- The partial Euler products of an infinite unary odd-prime chain cannot
tend to any nonnegative rational number. -/
theorem no_rational_euler_limit (q u : ℕ → ℕ) (A C : ℕ) (_hC : 0 < C)
    (hp : ∀ j, (q j).Prime) (hodd : 2 < q 0) (hg : StrictMono q)
    (hu : ∀ j, 0 < u j) (hs : ∀ j, q (j+1)+1 = 2^(u j)*q j)
    (lim : Tendsto (fun j => ∏ i ∈ Finset.range j, (1+(q (i+1) : ℝ)⁻¹))
      atTop (𝓝 ((A : ℝ) / C))) : False := by
  let E := fun j => ∏ i ∈ Finset.range j, (1+(q (i+1) : ℝ)⁻¹)
  let D := fun j => ∏ i ∈ Finset.range j, (2:ℕ)^(u i)
  have hq (i : ℕ) : (0:ℝ) < q i := by exact_mod_cast (hp i).pos
  have hd (j : ℕ) : D (j+1) = 2^(u j)*D j := by simp [D,Finset.prod_range_succ,mul_comm]
  have hdpos (j : ℕ) : 0 < D j := Finset.prod_pos (fun _ _ => pow_pos (by decide) _)
  have hs' (i : ℕ) : (q (i+1):ℝ)+1 = (2:ℝ)^(u i)*q i := by exact_mod_cast hs i
  have hE (j : ℕ) : 1 ≤ E j := Finset.one_le_prod (fun _ _ => by
    exact le_add_of_nonneg_right (inv_nonneg.mpr (hq _).le))
  have hCA : (1:ℝ) ≤ (A:ℝ)/C := ge_of_tendsto' lim hE
  have hA : 0 < A := by
    by_contra! ha
    have : A=0 := by omega
    norm_num [this] at hCA
  have hP (j : ℕ) : E j*(q j:ℝ) = (q 0:ℝ)*D j := by
    induction j with
    | zero => simp [E,D]
    | succ j ih =>
      rw [hd, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      change (∏ i ∈ Finset.range (j+1), _) * _ = _
      rw [Finset.prod_range_succ, mul_assoc]
      have hh : (1+(q (j+1):ℝ)⁻¹) * q (j+1) = q (j+1)+1 := by
        field_simp [ne_of_gt (hq (j+1))]
      rw [hh, hs' j]
      change E j * (2 ^ u j * q j) = _
      calc
        _ = (2:ℝ)^u j*(E j*q j) := by ring
        _ = _ := by rw [ih]; ring
  have eq (j : ℕ) : (q j:ℝ) / D j = (q 0:ℝ)/E j := by
    apply (div_eq_div_iff _ _).mpr
    · simpa only [mul_comm (q j:ℝ)] using hP j
    · exact_mod_cast (hdpos j).ne'
    · exact (lt_of_lt_of_le zero_lt_one (hE j)).ne'
  have hlim : Tendsto (fun j => (q j:ℝ)/D j) atTop (𝓝 ((q 0:ℝ)/((A:ℝ)/C))) := by
    simp_rw [eq]
    exact tendsto_const_nhds.div lim (lt_of_lt_of_le zero_lt_one hCA).ne'
  have target : (q 0:ℝ)/((A:ℝ)/C) = ((q 0*C:ℕ):ℝ) / A := by push_cast; rw [div_div_eq_mul_div]
  rw [target] at hlim
  exact no_rational_scaled_limit q u D (q 0*C) A hA hp hodd hg hu hdpos hs hd hlim

/-- The Euler factor of any infinite unary odd-prime chain exists and is irrational. -/
theorem irrational_unary_euler_product (q u : ℕ → ℕ)
    (hp : ∀ j, (q j).Prime) (hodd : 2 < q 0) (hg : StrictMono q)
    (hu : ∀ j, 0 < u j) (hs : ∀ j, q (j+1)+1 = 2^(u j)*q j) :
    Multipliable (fun j => 1+(q (j+1):ℝ)⁻¹) ∧
      Irrational (∏' j, (1+(q (j+1):ℝ)⁻¹)) := by
  have grow (n : ℕ) : 2^n+1 ≤ q n := by
    induction n with
    | zero => simp; omega
    | succ j ih =>
      have hpow : 2 ≤ 2^(u j) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (hu j)
      have hd := Nat.mul_le_mul_right (q j) hpow
      rw [← hs j] at hd
      rw [pow_succ]
      omega
  have sum : Summable fun j => (q (j+1):ℝ)⁻¹ :=
    summable_geometric_two.of_nonneg_of_le (fun j => by positivity) (fun j => by
      rw [one_div, inv_pow]
      apply inv_anti₀ (by positivity)
      exact_mod_cast (show 2^j ≤ q (j+1) from (Nat.le_succ _).trans ((grow j).trans (hg.monotone (Nat.le_succ _)))))
  have hprod := Real.multipliable_one_add_of_summable sum
  refine ⟨hprod,?_⟩
  rintro ⟨z,hz⟩
  have hlim := hprod.tendsto_prod_tprod_nat
  rw [← hz] at hlim
  have hn : (0:ℝ) ≤ z := ge_of_tendsto' hlim (fun _ => Finset.prod_nonneg (fun _ _ => by positivity))
  have rform : (z:ℝ) = z.num.natAbs/z.den := by
    calc
      _ = |(z:ℝ)| := (abs_of_nonneg hn).symm
      _ = _ := by rw [Rat.cast_def, abs_div, abs_of_nonneg (Nat.cast_nonneg z.den : (0:ℝ) ≤ z.den),
        Nat.cast_natAbs, Int.cast_abs]
  rw [rform] at hlim
  exact no_rational_euler_limit q u z.num.natAbs z.den z.den_pos hp hodd hg hu hs hlim

end UnitaryPrimeChain
