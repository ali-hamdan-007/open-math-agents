import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.ZMod.Basic
/-!
The definitions and proofs of `squarefree_count` and `abs_product` are copied from
`LeafArithmetic` in the ancestor reduction
Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R2.
The proofs of `blocks_product`, `four_pow_mod`, `block_mod`, and `residues`
are copied from `SquarefreeBlocks` in PR #55498, credited to Acelogic.
The squarefree block residue argument is credited to thematthewdunlop-cpu
(note #260891 in the original project).
-/
open scoped Classical
open Finset Polynomial
namespace Verify0822
theorem squarefree_count {n : ℕ} (hn:n≠0) :
    (n.divisors.filter Squarefree).card=2^n.primeFactors.card := by
  have cnt:=Nat.sum_divisors_filter_squarefree hn (f:=fun _=>(1:ℕ))
  rw [Nat.factors_eq n,List.toFinset_coe] at cnt
  simpa only [sum_const,nsmul_eq_mul,mul_one,card_powerset,Nat.cast_id,Nat.toFinset_factors] using cnt

theorem abs_product (S:Finset ℕ) (f:ℕ→ℤ) :
    (∏i∈S,f i).natAbs=∏i∈S,(f i).natAbs := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [prod_insert hi,prod_insert hi,Int.natAbs_mul,ih]

theorem blocks_product {m : ℕ} (hm : Odd m) :
    (∏ d ∈ m.divisors, ((cyclotomic d ℤ).eval (-4)).natAbs) = 4^m+1 := by
  have ev := congrArg (Polynomial.eval (-4 : ℤ)) (prod_cyclotomic_eq_X_pow_sub_one hm.pos ℤ)
  simp only [eval_prod,eval_sub,eval_pow,eval_X,eval_one] at ev
  rw [← abs_product,ev,hm.neg_pow]
  rw [show -(4:ℤ)^m-1 = -((4:ℤ)^m+1) by ring,Int.natAbs_neg]
  exact_mod_cast (Int.natAbs_natCast (4^m+1))

theorem four_pow_mod (k : ℕ) : (4 : ZMod 24)^(2+k) = 16 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.add_succ,pow_succ,ih]; decide

/-- All nontrivial odd squarefree blocks have the same residue modulo 24. -/
theorem block_mod {d : ℕ} (od : Odd d) (sq : Squarefree d) :
    ((cyclotomic d ℤ).eval (-4)).natAbs % 24 = if d=1 then 5 else 13 := by
  classical
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases one : d=1
    · subst d; norm_num [cyclotomic_one]
    rw [if_neg one]
    let B := fun i : ℕ => ((cyclotomic i ℤ).eval (-4)).natAbs
    let P := d.divisors.erase d
    let Q := P.erase 1
    have hd := Nat.mem_divisors.mpr ⟨dvd_refl d,od.pos.ne'⟩
    have h1 : 1 ∈ P := Finset.mem_erase.mpr ⟨Ne.symm one,Nat.mem_divisors.mpr ⟨one_dvd _,od.pos.ne'⟩⟩
    have count := squarefree_count od.pos.ne'
    rw [Nat.divisors_filter_squarefree_of_squarefree sq] at count
    obtain ⟨p,pp,dvd⟩ := Nat.exists_prime_and_dvd one
    have hp : 0 < d.primeFactors.card := Finset.card_pos.mpr
      ⟨p,Nat.mem_primeFactors.mpr ⟨pp,dvd,od.pos.ne'⟩⟩
    have ev : Even d.divisors.card := count ▸ Even.pow_of_ne_zero (by decide : Even 2) hp.ne'
    have cq : Even Q.card := by
      have c1 := Finset.card_erase_of_mem hd
      have c2 := Finset.card_erase_of_mem h1
      change P.card = _ at c1
      change Q.card = _ at c2
      obtain ⟨v,hv⟩ := ev
      exact Nat.even_iff.mpr (by omega)
    have val (i : ℕ) (hi : i ∈ Q) : (B i : ZMod 24) = 13 := by
      obtain ⟨i1,ip⟩ := Finset.mem_erase.mp hi
      obtain ⟨ine,idm⟩ := Finset.mem_erase.mp ip
      have div := Nat.dvd_of_mem_divisors idm
      have h := ih i (lt_of_le_of_ne (Nat.le_of_dvd od.pos div) ine)
        (od.of_dvd_nat div) (sq.squarefree_of_dvd div)
      rw [if_neg i1] at h
      apply ZMod.val_injective
      exact h
    have prodQ : ((∏ i ∈ Q,B i : ℕ) : ZMod 24)=1 := by
      push_cast
      rw [Finset.prod_congr rfl val,Finset.prod_const]
      obtain ⟨v,hv⟩ := cq
      rw [show Q.card=2*v by omega,pow_mul,show (13 : ZMod 24)^2=1 by decide,one_pow]
    have unit1 : B 1 = 5 := by norm_num [B,cyclotomic_one]
    have eqP := Finset.prod_erase_mul P B h1
    change (∏ i ∈ Q,B i)*B 1 = _ at eqP
    have hP : ((∏ i ∈ P,B i : ℕ) : ZMod 24) = 5 := by
      rw [← eqP,Nat.cast_mul,unit1,prodQ]
      decide
    have top : (∏ i ∈ P,B i)*B d = 4^d+1 := (Finset.prod_erase_mul _ _ hd).trans (blocks_product od)
    have hd2 : 2 ≤ d := by have := od.pos; omega
    have rhs : (4 : ZMod 24)^d=16 := by
      simpa only [show 2+(d-2)=d by omega] using four_pow_mod (d-2)
    have z := congrArg (fun x : ℕ => (x : ZMod 24)) top
    change (((∏ i ∈ P,B i)*B d : ℕ):ZMod 24)=((4^d+1:ℕ):ZMod 24) at z
    rw [Nat.cast_mul,hP,Nat.cast_add,Nat.cast_pow] at z
    change 5*(B d : ZMod 24) = 4^d+1 at z
    rw [rhs] at z
    have result : (B d : ZMod 24)=13 := by
      calc (B d : ZMod 24) = (5*5)*(B d : ZMod 24) := by rw [show 5*5=(1:ZMod 24) by decide,one_mul]
           _ = 5*(16+1) := by rw [mul_assoc,z]
           _ = 13 := by decide
    exact congrArg ZMod.val result


/-- Every nonsquarefree odd index has cyclotomic block congruent to one. -/
theorem block_mod_nonsquarefree {d : ℕ} (od : Odd d) (nsq : ¬ Squarefree d) :
    ((cyclotomic d ℤ).eval (-4)).natAbs % 24 = 1 := by
  classical
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have one : d ≠ 1 := fun h => nsq (h ▸ squarefree_one)
    let B := fun i : ℕ => ((cyclotomic i ℤ).eval (-4)).natAbs
    let P := d.divisors.erase d
    let Q := P.erase 1
    let R := Q.filter Squarefree
    have hd : d ∈ d.divisors := Nat.mem_divisors.mpr ⟨dvd_refl d,od.pos.ne'⟩
    have h1 : 1 ∈ P := Finset.mem_erase.mpr ⟨Ne.symm one,Nat.mem_divisors.mpr ⟨one_dvd _,od.pos.ne'⟩⟩
    have hR : R = (d.divisors.filter Squarefree).erase 1 := by
      ext i
      simp only [R, Q, P, mem_filter, mem_erase]
      grind
    have h1s : 1 ∈ d.divisors.filter Squarefree :=
      mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,od.pos.ne'⟩,squarefree_one⟩
    have rc : R.card = 2^d.primeFactors.card - 1 := by
      rw [hR, Finset.card_erase_of_mem h1s, squarefree_count od.pos.ne']
    obtain ⟨p,pp,dvd⟩ := Nat.exists_prime_and_dvd one
    have hp : 0 < d.primeFactors.card := Finset.card_pos.mpr
      ⟨p,Nat.mem_primeFactors.mpr ⟨pp,dvd,od.pos.ne'⟩⟩
    have ev : Even (2^d.primeFactors.card) := Even.pow_of_ne_zero (by decide : Even 2) hp.ne'
    have oc : Odd R.card := by
      obtain ⟨k,hk⟩ := ev
      have pos : 0 < 2^d.primeFactors.card := by positivity
      exact Nat.odd_iff.mpr (by omega)
    have val (i : ℕ) (hi : i ∈ Q) :
        (B i : ZMod 24) = if Squarefree i then 13 else 1 := by
      obtain ⟨i1,ip⟩ := Finset.mem_erase.mp hi
      obtain ⟨ine,idm⟩ := Finset.mem_erase.mp ip
      have div := Nat.dvd_of_mem_divisors idm
      apply ZMod.val_injective
      by_cases hs : Squarefree i
      · simp only [if_pos hs]
        exact (block_mod (od.of_dvd_nat div) hs).trans (if_neg i1)
      · simp only [if_neg hs]
        exact ih i (lt_of_le_of_ne (Nat.le_of_dvd od.pos div) ine) (od.of_dvd_nat div) hs
    have prodQ : ((∏ i ∈ Q,B i : ℕ) : ZMod 24)=13 := by
      push_cast
      rw [Finset.prod_congr rfl val, ← Finset.prod_filter, Finset.prod_const]
      change (13 : ZMod 24)^R.card = _
      obtain ⟨k,hk⟩ := oc
      rw [hk, pow_add, pow_mul, show (13 : ZMod 24)^2=1 by decide,one_pow,one_mul,pow_one]
    have unit1 : B 1 = 5 := by norm_num [B,cyclotomic_one]
    have eqP := Finset.prod_erase_mul P B h1
    change (∏ i ∈ Q,B i)*B 1 = _ at eqP
    have hP : ((∏ i ∈ P,B i : ℕ) : ZMod 24) = 17 := by
      rw [← eqP,Nat.cast_mul,unit1,prodQ]
      decide
    have top : (∏ i ∈ P,B i)*B d = 4^d+1 := (Finset.prod_erase_mul _ _ hd).trans (blocks_product od)
    have hd2 : 2 ≤ d := by have := od.pos; omega
    have rhs : (4 : ZMod 24)^d=16 := by
      simpa only [show 2+(d-2)=d by omega] using four_pow_mod (d-2)
    have z := congrArg (fun x : ℕ => (x : ZMod 24)) top
    change (((∏ i ∈ P,B i)*B d : ℕ):ZMod 24)=((4^d+1:ℕ):ZMod 24) at z
    rw [Nat.cast_mul,hP,Nat.cast_add,Nat.cast_pow] at z
    change 17*(B d : ZMod 24) = 4^d+1 at z
    rw [rhs] at z
    have result : (B d : ZMod 24)=1 := by
      calc (B d : ZMod 24) = (17*17)*(B d : ZMod 24) := by rw [show 17*17=(1:ZMod 24) by decide,one_mul]
           _ = 17*(16+1) := by rw [mul_assoc,z]
           _ = 1 := by decide
    exact congrArg ZMod.val result
#print axioms block_mod_nonsquarefree
theorem residues {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hd : p ∣ 4^m+1) :
    p%3 ≠ 0 ∧ p%4=1 ∧ p ≠ 2 := by
  have h2 : p ≠ 2 := by rintro rfl; have := dvd_pow (by decide : 2 ∣ 4) hm.ne'; omega
  have hmod := ((by decide : Nat.ModEq 3 4 1).pow m).add_right 1
  have h3 : (4^m+1)%3=2 := by simpa [Nat.ModEq] using hmod
  have p3 : p%3 ≠ 0 := by
    intro h
    have := (Nat.dvd_of_mod_eq_zero h).trans hd
    omega
  let : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.natCast_eq_zero_iff ..).mpr hd
  push_cast at hz
  have hs : ((2 : ZMod p)^m)^2 = -1 := by
    rw [← pow_mul,mul_comm m 2,pow_mul,show (2 : ZMod p)^2=4 by ring]
    linear_combination hz
  have := ZMod.mod_four_ne_three_of_sq_eq_neg_one hs
  have := hp.mod_two_eq_one_iff_ne_two.mpr h2
  exact ⟨p3,by omega,h2⟩

theorem block_mod_eight {d : ℕ} (od : Odd d) :
    ((cyclotomic d ℤ).eval (-4)).natAbs % 8 = if Squarefree d then 5 else 1 := by
  by_cases hs : Squarefree d
  · have h := block_mod od hs
    split_ifs at h with hd <;> simp only [if_pos hs] <;> omega
  · have h := block_mod_nonsquarefree od hs
    simp only [if_neg hs]
    omega

private theorem prime_list_product_mod_eight (L : List ℕ)
    (h : ∀ p ∈ L, p % 4 = 1) :
    (L.prod : ZMod 8) = 5 ^ L.countP (fun p => decide (p%8=5)) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have hp := h p (by simp)
    have hL := ih (fun q hq => h q (by simp [hq]))
    by_cases h5 : p%8=5
    · have hp5 : (p : ZMod 8) = 5 := by apply ZMod.val_injective; exact h5
      simp [List.prod_cons, h5, hp5, hL, pow_succ, mul_comm]
    · have hp1 : (p : ZMod 8) = 1 := by apply ZMod.val_injective; change p%8=1; omega
      simp [List.prod_cons, h5, hp1, hL]

theorem block_factor_parity {d : ℕ} (od : Odd d) :
    (((cyclotomic d ℤ).eval (-4)).natAbs.primeFactorsList.countP
      (fun p => decide (p%8=5))) % 2 = if Squarefree d then 1 else 0 := by
  let B := fun i : ℕ => ((cyclotomic i ℤ).eval (-4)).natAbs
  change ((B d).primeFactorsList.countP (fun p => decide (p%8=5))) % 2 = _
  have hd : d ∈ d.divisors := Nat.mem_divisors.mpr ⟨dvd_refl d,od.pos.ne'⟩
  have hf : B d ∣ 4^d+1 := (blocks_product od) ▸ Finset.dvd_prod_of_mem B hd
  have nz : B d ≠ 0 := by
    intro ze
    rw [ze, zero_dvd_iff] at hf
    exact (by positivity : 4^d+1≠0) hf
  have hr := prime_list_product_mod_eight (B d).primeFactorsList (fun p hp =>
    (residues od.pos (Nat.prime_of_mem_primeFactorsList hp)
      ((Nat.dvd_of_mem_primeFactorsList hp).trans hf)).2.1)
  rw [Nat.prod_primeFactorsList nz] at hr
  have hpow (k : ℕ) : (5 : ZMod 8)^k = if k%2=0 then 1 else 5 := by
    rw [show k = 2*(k/2)+k%2 by omega,pow_add,pow_mul,show (5 : ZMod 8)^2=1 by decide,
      one_pow,one_mul]
    have hm : k%2=0 ∨ k%2=1 := by omega
    rcases hm with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hpow] at hr
  have a := congrArg ZMod.val hr
  change B d % 8 = (if (B d).primeFactorsList.countP (fun p => decide (p%8=5)) % 2 = 0 then (1 : ZMod 8) else 5).val at a
  have b := block_mod_eight od
  change B d % 8 = _ at b
  rw [b] at a
  have v1 : (1 : ZMod 8).val = 1 := by decide
  have v5 : (5 : ZMod 8).val = 5 := by decide
  by_cases hs : Squarefree d
  · rw [if_pos hs]
    by_cases hk : (B d).primeFactorsList.countP (fun p => decide (p%8=5)) % 2 = 0
    · rw [if_pos hs, if_pos hk, v1] at a
      omega
    · omega
  · rw [if_neg hs]
    by_cases hk : (B d).primeFactorsList.countP (fun p => decide (p%8=5)) % 2 = 0
    · exact hk
    · rw [if_neg hs, if_neg hk, v5] at a
      omega
#print axioms block_factor_parity

/-- For seed factors, the 5 modulo 8 count splits into the 13 and 5 modulo 24 counts. -/
private theorem split_eight_count (L : List ℕ)
    (res : ∀ p ∈ L, p % 3 ≠ 0 ∧ p % 4 = 1) :
    L.countP (fun p => decide (p % 8 = 5)) =
      L.countP (fun p => decide (p % 24 = 13)) +
        L.countP (fun p => decide (p % 24 = 5)) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨h₃, h₄⟩ := res p (by simp)
    have hL := ih (fun q hq => res q (by simp [hq]))
    by_cases h₁₃ : p % 24 = 13
    · have h₈ : p % 8 = 5 := by omega
      simp [h₈, h₁₃]
      omega
    · by_cases h₅ : p % 24 = 5
      · have h₈ : p % 8 = 5 := by omega
        simp [h₈, h₅]
        omega
      · have h₈ : p % 8 ≠ 5 := by omega
        simp [h₈, h₁₃, h₅]
        omega

/-- The squarefree allowance is the parity of the combined 13 and 5 counts. -/
theorem block_thirteen_five_parity {d : ℕ} (od : Odd d) :
    let L := ((cyclotomic d ℤ).eval (-4)).natAbs.primeFactorsList
    (L.countP (fun p => decide (p % 24 = 13)) +
      L.countP (fun p => decide (p % 24 = 5))) % 2 = if Squarefree d then 1 else 0 := by
  let B := fun i : ℕ => ((cyclotomic i ℤ).eval (-4)).natAbs
  have hd : d ∈ d.divisors := Nat.mem_divisors.mpr ⟨dvd_refl d, od.pos.ne'⟩
  have hf : B d ∣ 4^d+1 := (blocks_product od) ▸ Finset.dvd_prod_of_mem B hd
  have res (p : ℕ) (hp : p ∈ (B d).primeFactorsList) : p % 3 ≠ 0 ∧ p % 4 = 1 := by
    obtain ⟨h₃, h₄, _⟩ := residues od.pos (Nat.prime_of_mem_primeFactorsList hp)
      ((Nat.dvd_of_mem_primeFactorsList hp).trans hf)
    exact ⟨h₃, h₄⟩
  dsimp only
  have parity := block_factor_parity od
  rw [split_eight_count _ res] at parity
  exact parity

/-- Deleting `x` factors and keeping only pairs changes the excess by at most `2*x+y`. -/
theorem pointwise_pairing_error {h x y δ : ℕ} (parity : δ = (h + y) % 2) :
    h - δ ≤ 2 * ((h - x) / 2) + (2 * x + y) ∧
      2 * ((h - x) / 2) ≤ h - δ + (2 * x + y) := by
  constructor <;> omega

/-- Sum the two pointwise inequalities over a finite collection of blocks. -/
theorem sum_pairing_error {ι : Type*} (I : Finset ι) (h x y δ : ι → ℕ)
    (parity : ∀ i ∈ I, δ i = (h i + y i) % 2) :
    (∑ i ∈ I, (h i - δ i)) ≤ 2 * (∑ i ∈ I, (h i - x i) / 2) +
      (2 * (∑ i ∈ I, x i) + ∑ i ∈ I, y i) ∧
    2 * (∑ i ∈ I, (h i - x i) / 2) ≤ (∑ i ∈ I, (h i - δ i)) +
      (2 * (∑ i ∈ I, x i) + ∑ i ∈ I, y i) := by
  have upper := Finset.sum_le_sum (s := I)
    (fun i hi => (pointwise_pairing_error (x := x i) (parity i hi)).1)
  have lower := Finset.sum_le_sum (s := I)
    (fun i hi => (pointwise_pairing_error (x := x i) (parity i hi)).2)
  simp only [Finset.mul_sum]
  simpa only [Finset.sum_add_distrib] using And.intro upper lower

/-- Compare the full excess with the pairs of retained roots in each cyclotomic block. -/
theorem block_pairing_error {m : ℕ} (odd : Odd m) (retained : ℕ → ℕ) {X Y : ℕ} :
    let factors := fun d => ((cyclotomic d ℤ).eval (-4)).natAbs.primeFactorsList
    let h := fun d => (factors d).countP (fun p => decide (p % 24 = 13))
    let y := fun d => (factors d).countP (fun p => decide (p % 24 = 5))
    let E := ∑ d ∈ m.divisors, (h d - (if Squarefree d then 1 else 0))
    let G := ∑ d ∈ m.divisors, retained d / 2
    (∀ d ∈ m.divisors, retained d ≤ h d) →
    (∑ d ∈ m.divisors, (h d - retained d)) ≤ X →
    (∑ d ∈ m.divisors, y d) ≤ Y →
    E ≤ 2 * G + (2 * X + Y) ∧ 2 * G ≤ E + (2 * X + Y) := by
  intro factors h y E G sub bx by_
  let x := fun d => h d - retained d
  let δ := fun d : ℕ => if Squarefree d then 1 else 0
  have parity (d : ℕ) (hd : d ∈ m.divisors) : δ d = (h d + y d) % 2 :=
    (block_thirteen_five_parity (odd.of_dvd_nat (Nat.dvd_of_mem_divisors hd))).symm
  have sums := sum_pairing_error m.divisors h x y δ parity
  have same : (∑ d ∈ m.divisors, (h d - x d) / 2) = G := by
    apply Finset.sum_congr rfl
    intro d hd
    dsimp [x]
    congr 1
    have := sub d hd
    omega
  rw [same] at sums
  change E ≤ 2 * G + (2 * (∑ d ∈ m.divisors, x d) + ∑ d ∈ m.divisors, y d) ∧
    2 * G ≤ E + (2 * (∑ d ∈ m.divisors, x d) + ∑ d ∈ m.divisors, y d) at sums
  change (∑ d ∈ m.divisors, x d) ≤ X at bx
  obtain ⟨up, down⟩ := sums
  constructor <;> omega

#print axioms block_thirteen_five_parity
#print axioms pointwise_pairing_error
#print axioms sum_pairing_error
#print axioms block_pairing_error

end Verify0822
