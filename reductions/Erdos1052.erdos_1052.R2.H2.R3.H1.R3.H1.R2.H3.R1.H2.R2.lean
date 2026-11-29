import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R1
import Mathlib.Data.List.Perm.Subperm
import Mathlib.GroupTheory.OrderOfElement

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R2.H3.R1.H2.R2
-- Credit: @ali-hamdan-007

/-!
For a fixed core, the cyclotomic excess differs by a bounded amount from
twice the number of pairs of ordinary roots in each exact order. A root is
ordinary when its prime is outside the core. Before pairing, discard roots
whose odd-prime descent reaches the core or the prime 3.
The remaining pair count is the first hypothesis. The second hypothesis
bounds the number of discarded roots.

The squarefree residue calculation is from Acelogic and
thematthewdunlop-cpu. We reuse the weight and source-valuation results
from the ancestor LeafArithmetic reduction, which credits npnelson and
Rexarrior for source uniqueness. The power-of-two factorization reuses
the ancestor result derived from Progren. The pairing argument and its
formalization are new.
-/

open Finset Polynomial
open scoped Classical

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R1_H2_R2

open SquarefreeBlocks (blocks_product four_pow_mod block_mod residues)
open LeafArithmetic (squarefree_count weight_prod)
open LeafArithmetic.Forest (seed_source_exclusive joint_core_budget)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3 (sigma_power_two_times)

/-- Every nonsquarefree odd index has cyclotomic block congruent to one. -/
private theorem block_mod_nonsquarefree {d : ℕ} (od : Odd d) (nsq : ¬ Squarefree d) :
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
private theorem block_mod_eight {d : ℕ} (od : Odd d) :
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

private theorem block_factor_parity {d : ℕ} (od : Odd d) :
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
private theorem block_thirteen_five_parity {d : ℕ} (od : Odd d) :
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
private theorem pointwise_pairing_error {h x y δ : ℕ} (parity : δ = (h + y) % 2) :
    h - δ ≤ 2 * ((h - x) / 2) + (2 * x + y) ∧
      2 * ((h - x) / 2) ≤ h - δ + (2 * x + y) := by
  constructor <;> omega

/-- Sum the two pointwise inequalities over a finite collection of blocks. -/
private theorem sum_pairing_error {ι : Type*} (I : Finset ι) (h x y δ : ι → ℕ)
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
private theorem block_pairing_error {m : ℕ} (odd : Odd m) (retained : ℕ → ℕ) {X Y : ℕ} :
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



private theorem seed_outside_core {a c K q : ℕ} {S : Finset ℕ}
    (pr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (balance : (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p))
    (qp : q.Prime) (q₂ : q ≠ 2) (qc : ¬ q ∣ c) (qf : q ∣ 2^a+1) : q ∈ S := by
  have no₂ : ¬ q ∣ 2 := fun h => q₂ ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp h)
  have noBase : ¬ q ∣ 2*(2^a*c) := by
    rw [qp.dvd_mul, qp.dvd_mul]
    exact fun h => h.elim no₂ (fun h => h.elim (fun h => no₂ (qp.dvd_of_dvd_pow h)) qc)
  have qr : q ∣ 2*(2^a*c)*(∏ p ∈ S,p) := by
    rw [← balance]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left qf _) _
  obtain ⟨p, hp, hpq⟩ := (qp.prime.dvd_finsetProd_iff _).mp ((qp.dvd_mul.mp qr).resolve_left noBase)
  rwa [(Nat.prime_dvd_prime_iff_eq qp (pr p hp).1).mp hpq]

private theorem shift_ternary_budget {a c K : ℕ} {S : Finset ℕ} (c0 : c ≠ 0)
    (pr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (balance : (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p)) :
    (∑ p ∈ S, (1+p).factorization 3) ≤ c.factorization 3 + 1 := by
  have shift : (∏ p ∈ S, (1+p)) ∣ 2*(2^a*c)*(∏ p ∈ S,p) := by
    rw [← balance]
    exact dvd_mul_left _ _
  have hp : ∀ p ∈ S, p ≠ 0 := fun p hp => (pr p hp).1.ne_zero
  have hs : ∀ p : ℕ, p ∈ S → 1+p ≠ 0 := fun p _ => by omega
  have cpos : 0 < c := Nat.pos_of_ne_zero c0
  have f := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hs)
    (mul_ne_zero (by positivity) (prod_ne_zero_iff.mpr hp))).mpr shift 3
  rw [Nat.factorization_prod_apply hs,
    Nat.factorization_mul (by positivity : 2*(2^a*c)≠0) (prod_ne_zero_iff.mpr hp),
    Nat.factorization_mul (by decide : 2≠0) (by positivity : 2^a*c≠0),
    Nat.factorization_mul (by positivity : 2^a≠0) c0] at f
  simp only [Finsupp.add_apply] at f
  rw [Nat.factorization_prod_apply hp] at f
  have simple : (∑ p ∈ S, p.factorization 3) ≤ 1 := by
    have eq : (∑ p ∈ S, p.factorization 3) = ∑ p ∈ S, if p = 3 then 1 else 0 := by
      apply sum_congr rfl
      intro p hp
      rw [(pr p hp).1.factorization, Finsupp.single_apply]
    rw [eq, Finset.sum_boole]
    exact card_le_one.mpr (fun p hp q hq =>
      (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  have t0 : (2:ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have tpow : (2^a:ℕ).factorization 3 = 0 := by
    exact Nat.factorization_eq_zero_of_not_dvd
      (fun h => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h))
  simp only [t0, tpow, zero_add] at f
  omega

private theorem root_filter_nodup {n : ℕ} (w : ℕ → Bool)
    (val : ∀ p ∈ n.primeFactorsList, w p = true → n.factorization p ≤ 1) :
    (n.primeFactorsList.filter w).Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro p
  by_cases hw : w p = true
  · rw [List.count_filter]
    · rw [Nat.primeFactorsList_count_eq]
      by_cases hp : p ∈ n.primeFactorsList
      · exact val p hp hw
      · rw [← Nat.primeFactorsList_count_eq, List.count_eq_zero_of_not_mem hp]
        decide
    · exact hw
  · exact (List.count_eq_zero_of_not_mem (fun h => hw (List.mem_filter.mp h).2)).le.trans (by decide)


private theorem decide_and_eq (P Q : Prop) [Decidable P] [Decidable Q] :
    decide (P ∧ Q) = (decide P && decide Q) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

private theorem count_split_core (L : List ℕ) (c r : ℕ) :
    L.countP (fun p => decide (p % 24 = r)) =
      L.countP (fun p => decide (p % 24 = r ∧ p ∣ c)) +
      L.countP (fun p => decide (p % 24 = r ∧ ¬ p ∣ c)) := by
  simpa only [List.countP_eq_length_filter, List.filter_filter, decide_and_eq, decide_not] using
    List.countP_eq_countP_filter_add L (fun p => decide (p % 24 = r)) (fun p => decide (p ∣ c))

private theorem joint_residue_core_budget {m c K : ℕ} {S : Finset ℕ} (odd : Odd c)
    (pr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^(2*m)*c)
    (balance : (2^(2*m)+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^(2*m)*c)*(∏ p ∈ S,p)) :
    (2^(2*m)+1).primeFactorsList.countP (fun p => decide (p % 24 = 13 ∧ p ∣ c)) +
      (2^(2*m)+1).primeFactorsList.countP (fun p => decide (p % 24 = 5 ∧ p ∣ c)) ≤
      c.primeFactorsList.length := by
  let F := 2^(2*m)+1
  let L := F.primeFactorsList.filter (fun p => decide (p ∣ c))
  have spl : L.length =
      L.countP (fun p => decide (p % 24 = 13)) +
      L.countP (fun p => decide (p % 24 ≠ 13)) := by
    simpa using L.length_eq_countP_add_countP (fun p => decide (p % 24 = 13))
  have comp : L.countP (fun p => decide (p % 24 = 5)) ≤
      L.countP (fun p => decide (p % 24 ≠ 13)) := by
    exact List.countP_mono_left fun p _ hp => by simp_all
  have sp : L.Subperm c.primeFactorsList := by
    apply List.subperm_iff_count.mpr
    intro p
    by_cases hpc : p ∣ c
    · change (F.primeFactorsList.filter (fun p => decide (p ∣ c))).count p ≤ _
      rw [List.count_filter (p := fun k : ℕ => decide (k ∣ c)) (a := p) (decide_eq_true_eq.mpr hpc), Nat.primeFactorsList_count_eq,
        Nat.primeFactorsList_count_eq]
      by_cases pp : p.Prime
      · have hpm : p ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨pp,hpc,odd.pos.ne'⟩
        have v := joint_core_budget odd pr balance hpm
        change F.factorization p + (∑ t ∈ S, (1+t).factorization p) ≤ c.factorization p at v
        change F.factorization p ≤ _
        omega
      · rw [Nat.factorization_eq_zero_of_not_prime F pp]
        omega
    · rw [List.count_eq_zero_of_not_mem (l := L)]
      · omega
      · intro hp
        exact hpc (decide_eq_true_eq.mp (List.mem_filter.mp hp).2)
  have sumLe : L.countP (fun p => decide (p % 24 = 13)) +
      L.countP (fun p => decide (p % 24 = 5)) ≤ c.primeFactorsList.length := by
    have leng := sp.length_le
    omega
  simpa only [L, F, List.countP_eq_length_filter, List.filter_filter, decide_and_eq] using sumLe

private theorem outside_five_budget {m c K : ℕ} {S : Finset ℕ}
    (mOdd : Odd m) (cOdd : Odd c) (K0 : K ≠ 0)
    (pr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^(2*m)*c)
    (balance : (2^(2*m)+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^(2*m)*c)*(∏ p ∈ S,p)) :
    (2^(2*m)+1).primeFactorsList.countP (fun p => decide (p % 24 = 5 ∧ ¬ p ∣ c)) ≤
      c.factorization 3 + 1 := by
  let F := 2^(2*m)+1
  let w := fun p : ℕ => decide (p % 24 = 5 ∧ ¬ p ∣ c)
  let L := F.primeFactorsList.filter w
  have ordinary (p : ℕ) (hp : p ∈ F.primeFactorsList) (hw : w p = true) : p ∈ S := by
    have hw' := decide_eq_true_eq.mp hw
    have pd := Nat.dvd_of_mem_primeFactorsList hp
    exact seed_outside_core pr balance (Nat.prime_of_mem_primeFactorsList hp) (by omega)
      hw'.2 pd
  have nodup : L.Nodup := by
    apply root_filter_nodup
    intro p hp hw
    have sp := ordinary p hp hw
    exact (seed_source_exclusive (by have := mOdd.pos; omega) cOdd.pos.ne' K0 sp pr balance
      (Nat.dvd_of_mem_primeFactorsList hp)).1.le
  have sub : L.toFinset ⊆ S.filter (fun p => p % 24 = 5) := by
    intro p hp
    have mem := List.mem_filter.mp (List.mem_toFinset.mp hp)
    exact mem_filter.mpr ⟨ordinary p mem.1 mem.2,(decide_eq_true_eq.mp mem.2).1⟩
  have count : (S.filter (fun p => p % 24 = 5)).card ≤ ∑ p ∈ S, (1+p).factorization 3 := by
    have count_eq : (∑ p ∈ S, if p % 24 = 5 then (1 : ℕ) else 0) =
        (S.filter (fun p => p % 24 = 5)).card := by
      simp only [Finset.sum_boole, Nat.cast_id]
    rw [← count_eq]
    apply sum_le_sum
    intro p hp
    split_ifs with h
    · exact Nat.prime_three.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero (by omega))
    · omega
  simpa only [F, w, L, List.countP_eq_length_filter, List.toFinset_card_of_nodup nodup] using
    ((card_le_card sub).trans (count.trans (shift_ternary_budget cOdd.pos.ne' pr balance)))


/-- Global comparison using multiplicity counts after removing the core primes. -/
private theorem ordinary_block_pairing {m c K : ℕ} {S : Finset ℕ}
    (mOdd : Odd m) (cOdd : Odd c) (K0 : K ≠ 0)
    (pr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^(2*m)*c)
    (balance : (2^(2*m)+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^(2*m)*c)*(∏ p ∈ S,p)) :
    let L := fun d => ((cyclotomic d ℤ).eval (-4)).natAbs.primeFactorsList
    let E := ∑ d ∈ m.divisors, ((L d).countP (fun p => decide (p % 24 = 13)) -
      (if Squarefree d then 1 else 0))
    let P := ∑ d ∈ m.divisors,
      (L d).countP (fun p => decide (p % 24 = 13 ∧ ¬ p ∣ c)) / 2
    let B := 2 * c.primeFactorsList.length + c.factorization 3 + 1
    E ≤ 2 * P + B ∧ 2 * P ≤ E + B := by
  intro L E P B
  let F := 2^(2*m)+1
  let D := fun d => ((cyclotomic d ℤ).eval (-4)).natAbs
  let h := fun d => (L d).countP (fun p => decide (p % 24 = 13))
  let y := fun d => (L d).countP (fun p => decide (p % 24 = 5))
  let R := fun d => (L d).countP (fun p => decide (p % 24 = 13 ∧ ¬ p ∣ c))
  let X := F.primeFactorsList.countP (fun p => decide (p % 24 = 13 ∧ p ∣ c))
  let Y := F.primeFactorsList.countP (fun p => decide (p % 24 = 5))
  have fac : (∏ d ∈ m.divisors, D d) = F := by
    calc
      _ = 4^m+1 := blocks_product mOdd
      _ = _ := by dsimp [F]; rw [pow_mul]; rfl
  have nz : ∀ d ∈ m.divisors, D d ≠ 0 :=
    prod_ne_zero_iff.mp (fac ▸ (by dsimp [F]; positivity : F ≠ 0))
  have sum_eq (w : ℕ → Bool) :
      (∑ d ∈ m.divisors, (L d).countP w) = F.primeFactorsList.countP w := by
    exact (weight_prod w m.divisors D nz).symm.trans (congrArg (fun n : ℕ => n.primeFactorsList.countP w) fac)
  have split (d : ℕ) : h d =
      (L d).countP (fun p => decide (p % 24 = 13 ∧ p ∣ c)) + R d := count_split_core (L d) c 13
  have sub (d : ℕ) (_ : d ∈ m.divisors) : R d ≤ h d := by
    have := split d
    omega
  have sumsX : (∑ d ∈ m.divisors, (h d - R d)) = X := by
    calc
      _ = ∑ d ∈ m.divisors, (L d).countP (fun p => decide (p % 24 = 13 ∧ p ∣ c)) := by
        apply sum_congr rfl
        intro d _
        have := split d
        omega
      _ = _ := sum_eq _
  have sumsY : (∑ d ∈ m.divisors, y d) = Y := sum_eq _
  have pairs := block_pairing_error (X := X) (Y := Y) mOdd R sub sumsX.le sumsY.le
  change E ≤ 2 * P + (2 * X + Y) ∧ 2 * P ≤ E + (2 * X + Y) at pairs
  have bc := joint_residue_core_budget cOdd pr balance
  have by_ := outside_five_budget mOdd cOdd K0 pr balance
  have sy := count_split_core F.primeFactorsList c 5
  change Y = _ at sy
  have bound : 2 * X + Y ≤ B := by
    change X + F.primeFactorsList.countP (fun p => decide (p % 24 = 5 ∧ p ∣ c)) ≤ _ at bc
    change F.primeFactorsList.countP (fun p => decide (p % 24 = 5 ∧ ¬ p ∣ c)) ≤ _ at by_
    dsimp [B]
    omega
  obtain ⟨upper, lower⟩ := pairs
  constructor <;> omega


private theorem seed_dvd_iff_pow {q d : ℕ} (odd : Odd d) :
    q ∣ 4^d+1 ↔ (-4 : ZMod q)^d = 1 := by
  rw [← ZMod.natCast_eq_zero_iff (4^d+1) q, Nat.cast_add, Nat.cast_pow]
  push_cast
  change (4 : ZMod q)^d+1=0 ↔ (-(4 : ZMod q))^d=1
  rw [odd.neg_pow]
  constructor <;> intro h <;> linear_combination -h

/-- A multiplicity-one prime in the seed belongs precisely to its exact-order block. -/
private theorem simple_root_block_iff {m q d : ℕ} (mOdd : Odd m) (qp : q.Prime)
    (hd : d ∈ m.divisors) (qSimple : (4^m+1).factorization q = 1) :
    q ∣ ((cyclotomic d ℤ).eval (-4)).natAbs ↔ orderOf (-4 : ZMod q) = d := by
  classical
  let D := fun d => ((cyclotomic d ℤ).eval (-4)).natAbs
  let e := orderOf (-4 : ZMod q)
  have divD (j i : ℕ) (oj : Odd j) (hi : i ∈ j.divisors) : D i ∣ 4^j+1 :=
    blocks_product oj ▸ dvd_prod_of_mem D hi
  have index_dvd (i : ℕ) (oi : Odd i) (qD : q ∣ D i) : e ∣ i := by
    have hi : i ∈ i.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl,oi.pos.ne'⟩
    exact orderOf_dvd_iff_pow_eq_one.mpr ((seed_dvd_iff_pow oi).mp (qD.trans (divD i i oi hi)))
  have exists_div (j : ℕ) (oj : Odd j) (qj : q ∣ 4^j+1) :
      ∃ i ∈ j.divisors, q ∣ D i := by
    have divP : q ∣ ∏ i ∈ j.divisors, D i := blocks_product oj ▸ qj
    exact (qp.prime.dvd_finsetProd_iff _).mp divP
  have ddvd := Nat.dvd_of_mem_divisors hd
  have dOdd := mOdd.of_dvd_nat ddvd
  constructor
  · intro qD
    have edvd := index_dvd d dOdd qD
    have eOdd := dOdd.of_dvd_nat edvd
    have qE : q ∣ 4^e+1 :=
      (seed_dvd_iff_pow eOdd).mpr (pow_orderOf_eq_one (-4 : ZMod q))
    obtain ⟨i, hi, qi⟩ := exists_div e eOdd qE
    have idvd := Nat.dvd_of_mem_divisors hi
    have eqi : i = e := Nat.dvd_antisymm idvd (index_dvd i (eOdd.of_dvd_nat idvd) qi)
    have im : i ∈ m.divisors := Nat.mem_divisors.mpr ⟨idvd.trans (edvd.trans ddvd),mOdd.pos.ne'⟩
    have nz : ∀ i ∈ m.divisors, D i ≠ 0 := by
      apply prod_ne_zero_iff.mp
      rw [show (∏ l ∈ m.divisors, D l) = _ from blocks_product mOdd]
      positivity
    have value : (∑ i ∈ m.divisors, (D i).factorization q) = 1 := by
      rwa [← Nat.factorization_prod_apply nz,
        show (∏ l ∈ m.divisors, D l) = _ from blocks_product mOdd]
    by_contra different
    have id : i ≠ d := fun h => different (eqi.symm.trans h)
    have two : ({i,d} : Finset ℕ) ⊆ m.divisors := by simp [insert_subset_iff,im,hd]
    have le := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun l => (D l).factorization q) two (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_insert (by simpa only [mem_singleton] using id), Finset.sum_singleton, value] at le
    have ip := qp.factorization_pos_of_dvd (nz i im) qi
    have dp := qp.factorization_pos_of_dvd (nz d hd) qD
    omega
  · intro he
    have qD : q ∣ 4^d+1 := (seed_dvd_iff_pow dOdd).mpr
      (orderOf_dvd_iff_pow_eq_one.mp (he ▸ dvd_rfl))
    obtain ⟨i, hi, qi⟩ := exists_div d dOdd qD
    have idvd := Nat.dvd_of_mem_divisors hi
    have eqi : i = d := Nat.dvd_antisymm idvd (he ▸ index_dvd i (dOdd.of_dvd_nat idvd) qi)
    exact eqi ▸ qi



/-- The retained multiplicity count is the number of ordinary roots of this exact order. -/
private theorem ordinary_block_count {m c K d : ℕ} {S : Finset ℕ}
    (mOdd : Odd m) (cOdd : Odd c) (K0 : K ≠ 0)
    (pr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^(2*m)*c)
    (balance : (2^(2*m)+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^(2*m)*c)*(∏ p ∈ S,p))
    (hd : d ∈ m.divisors) :
    ((cyclotomic d ℤ).eval (-4)).natAbs.primeFactorsList.countP
      (fun p => decide (p % 24 = 13 ∧ ¬ p ∣ c)) =
    (S.filter (fun p => p % 24 = 13 ∧ p ∣ 4^m+1 ∧ orderOf (-4 : ZMod p) = d)).card := by
  classical
  let D := fun i => ((cyclotomic i ℤ).eval (-4)).natAbs
  let F := 4^m+1
  let w := fun p : ℕ => decide (p % 24 = 13 ∧ ¬ p ∣ c)
  let L := (D d).primeFactorsList.filter w
  have seed : 2^(2*m)+1 = F := by dsimp [F]; rw [pow_mul]; rfl
  have qD : D d ∣ F := by
    change D d ∣ 4^m+1
    rw [← blocks_product mOdd]
    exact dvd_prod_of_mem D hd
  have dnz : D d ≠ 0 := by
    intro z
    have fz := zero_dvd_iff.mp (z ▸ qD)
    exact (by dsimp [F]; positivity : F ≠ 0) fz
  have simple (p : ℕ) (sp : p ∈ S) (pf : p ∣ F) : F.factorization p = 1 := by
    have aPos : 0 < 2*m := by have := mOdd.pos; omega
    rw [← seed]
    exact (seed_source_exclusive aPos cOdd.pos.ne' K0 sp pr balance (seed ▸ pf)).1
  have ordinary (p : ℕ) (hp : p ∈ (D d).primeFactorsList) (hw : w p = true) :
      p ∈ S ∧ p ∣ F := by
    have hw' := decide_eq_true_eq.mp hw
    have pf := (Nat.dvd_of_mem_primeFactorsList hp).trans qD
    exact ⟨seed_outside_core pr balance (Nat.prime_of_mem_primeFactorsList hp) (by omega)
      hw'.2 (seed ▸ pf), pf⟩
  have nodup : L.Nodup := by
    apply root_filter_nodup
    intro p hp hw
    obtain ⟨sp,pf⟩ := ordinary p hp hw
    have le := (Nat.factorization_le_iff_dvd dnz (by dsimp [F]; positivity)).mpr qD p
    rw [simple p sp pf] at le
    exact le
  have same : L.toFinset = S.filter (fun p => p % 24 = 13 ∧ p ∣ F ∧ orderOf (-4 : ZMod p) = d) := by
    ext p
    simp only [List.mem_toFinset, mem_filter]
    change p ∈ (D d).primeFactorsList.filter w ↔ _
    rw [List.mem_filter]
    constructor
    · rintro ⟨hp, hw⟩
      obtain ⟨sp,pf⟩ := ordinary p hp hw
      have eq := (simple_root_block_iff mOdd (pr p sp).1 hd (simple p sp pf)).mp
        (Nat.dvd_of_mem_primeFactorsList hp)
      exact ⟨sp,(decide_eq_true_eq.mp hw).1,pf,eq⟩
    · rintro ⟨sp, hm, pf, eq⟩
      have nc : ¬ p ∣ c := fun h => (pr p sp).2 (dvd_mul_of_dvd_right h _)
      have dv := (simple_root_block_iff mOdd (pr p sp).1 hd (simple p sp pf)).mpr eq
      exact ⟨(Nat.mem_primeFactorsList_iff_dvd dnz (pr p sp).1).mpr dv,
        decide_eq_true_eq.mpr ⟨hm,nc⟩⟩
  rw [List.countP_eq_length_filter]
  change L.length = _
  rw [← List.toFinset_card_of_nodup nodup, same]

/-- The fixed-core comparison with (P) defined by exact-order ordinary root counts. -/
private theorem ordinary_order_pairing {m c K : ℕ} {S : Finset ℕ}
    (mOdd : Odd m) (cOdd : Odd c) (K0 : K ≠ 0)
    (pr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^(2*m)*c)
    (balance : (2^(2*m)+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^(2*m)*c)*(∏ p ∈ S,p)) :
    let L := fun d => ((cyclotomic d ℤ).eval (-4)).natAbs.primeFactorsList
    let E := ∑ d ∈ m.divisors, ((L d).countP (fun p => decide (p % 24 = 13)) -
      (if Squarefree d then 1 else 0))
    let P := ∑ d ∈ m.divisors,
      (S.filter (fun p => p % 24 = 13 ∧ p ∣ 4^m+1 ∧ orderOf (-4 : ZMod p) = d)).card / 2
    let B := 2 * c.primeFactorsList.length + c.factorization 3 + 1
    E ≤ 2 * P + B ∧ 2 * P ≤ E + B := by
  intro L E P B
  have counts : (∑ d ∈ m.divisors, (L d).countP
        (fun p => decide (p % 24 = 13 ∧ ¬ p ∣ c)) / 2) = P := by
    apply sum_congr rfl
    intro d hd
    rw [ordinary_block_count mOdd cOdd K0 pr balance hd]
  have cmp := ordinary_block_pairing mOdd cOdd K0 pr balance
  dsimp only at cmp
  rw [counts] at cmp
  exact cmp


/-- The pairing comparison uses the same balance and exponent as the exact H2 target. -/
private theorem ordinary_pairing_from_target_balance {a c : ℕ} {S : Finset ℕ}
    (aMod : a % 4 = 2) (cOdd : Odd c)
    (pr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (balance : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p)) :
    let m := a / 2
    let L := fun d => ((cyclotomic d ℤ).eval (-4)).natAbs.primeFactorsList
    let E := ∑ d ∈ m.divisors, ((L d).countP (fun p => decide (p % 24 = 13)) -
      (if Squarefree d then 1 else 0))
    let P := ∑ d ∈ m.divisors,
      (S.filter (fun p => p % 24 = 13 ∧ p ∣ 4^m+1 ∧ orderOf (-4 : ZMod p) = d)).card / 2
    let B := 2 * c.primeFactorsList.length + c.factorization 3 + 1
    E ≤ 2 * P + B ∧ 2 * P ≤ E + B := by
  intro m L E P B
  have ha : 0 < a := by omega
  have mOdd : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
  have aEq : a = 2*m := by dsimp [m]; omega
  let K := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  have K0 : K ≠ 0 := prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  have normalized := balance
  rw [sigma_power_two_times ha cOdd] at normalized
  rw [aEq] at pr normalized
  exact ordinary_order_pairing mOdd cOdd K0 pr normalized



private theorem filter_pairs_le {α β : Type*} [DecidableEq β]
    (R : Finset α) (I : Finset β) (f : α → β) (bad : α → Prop)
    [DecidablePred bad] [DecidablePred (fun p => ¬ bad p)] :
    (∑ d ∈ I, (R.filter (fun p => f p = d)).card / 2) ≤
      (∑ d ∈ I, ((R.filter (fun p => ¬ bad p)).filter (fun p => f p = d)).card / 2) +
        (R.filter bad).card := by
  classical
  have point (d : β) :
      (R.filter (fun p => f p = d)).card / 2 ≤
        ((R.filter (fun p => ¬ bad p)).filter (fun p => f p = d)).card / 2 +
        ((R.filter bad).filter (fun p => f p = d)).card := by
    have split := card_filter_add_card_filter_not (s := R.filter (fun p => f p = d)) bad
    rw [Finset.filter_comm (fun p => f p = d) bad R,
      Finset.filter_comm (fun p => f p = d) (fun p => ¬ bad p) R] at split
    omega
  have total := sum_le_sum (s := I) (fun d _ => point d)
  rw [sum_add_distrib, sum_card_fiberwise_eq_card_filter] at total
  exact total.trans (Nat.add_le_add_left (Finset.card_filter_le _ _) _)

/-- A bound on pairs of roots of the same order whose odd descents avoid the core and 3. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ T : ℕ, ∃ G : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      let reaches := Relation.ReflTransGen (fun p q : ℕ => p ∈ S ∧ q.Prime ∧ q ≠ 2 ∧ q ∣ 1+p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1+p)) = (2*b) * (∏ p ∈ S, p) →
      a % 4 = 2 →
      a.factorization 3 ≤ c.primeFactorsList.length+4 →
      (3 ∣ c ∨ ¬ 3 ∣ (∏ p ∈ c.primeFactors, (1+p^c.factorization p)) ∨
        (Even a ∧ ∃ p ∈ c.primeFactors, p%12=5 ∧ p ∣ 2^a+1 ∧
          a.factorization 2 < (p-1).factorization 2)) →
      2^(a/2).primeFactors.card ≤ T →
      (∑ d ∈ (a/2).divisors, (S.filter (fun p =>
        p % 24 = 13 ∧ p ∣ 4^(a/2)+1 ∧ orderOf (-4 : ZMod p) = d ∧
        ¬ (∃ q : ℕ, reaches p q ∧ (q ∣ c ∨ q = 3)))).card / 2) ≤ G

/-- A valuation budget for roots whose odd descents reach the core or 3. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
    let reaches := Relation.ReflTransGen (fun p q : ℕ => p ∈ S ∧ q.Prime ∧ q ≠ 2 ∧ q ∣ 1+p)
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1+p)) = (2*b) * (∏ p ∈ S, p) →
    a % 4 = 2 →
    (S.filter (fun p => p % 24 = 13 ∧ p ∣ 4^(a/2)+1 ∧
      ∃ q : ℕ, reaches p q ∧ (q ∣ c ∨ q = 3))).card ≤ c.primeFactorsList.length + 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R1.H2 := by
  classical
  intro good_bound bad_bound c odd powerful T
  obtain ⟨G, hg⟩ := good_bound c odd powerful T
  refine ⟨2 * (G + c.primeFactorsList.length + 1) + (2 * c.primeFactorsList.length +
    c.factorization 3 + 1), ?_⟩
  intro a S b u ha hs hI pr balance modFour vThree alt support
  let m := a/2
  let reaches := Relation.ReflTransGen (fun p q : ℕ => p ∈ S ∧ q.Prime ∧ q ≠ 2 ∧ q ∣ 1+p)
  let bad := fun p => ∃ q : ℕ, reaches p q ∧ (q ∣ c ∨ q = 3)
  let order := fun p : ℕ => orderOf (-4 : ZMod p)
  let R := S.filter (fun p => p % 24 = 13 ∧ p ∣ 4^m+1)
  have hGood := hg a S ha hs hI pr balance modFour vThree alt support
  have hBad := bad_bound c odd a S pr balance modFour
  have hPair := ordinary_pairing_from_target_balance modFour odd pr balance
  dsimp only at hGood hBad hPair
  have badEq : R.filter bad = S.filter (fun p => p % 24 = 13 ∧ p ∣ 4^m+1 ∧ bad p) := by
    simp only [R, filter_filter, and_assoc, and_left_comm, and_comm]
  have cleanEq (d : ℕ) :
      ((R.filter (fun p => ¬ bad p)).filter (fun p => order p = d)) =
        S.filter (fun p => p % 24 = 13 ∧ p ∣ 4^m+1 ∧ order p = d ∧ ¬ bad p) := by
    simp only [R, filter_filter, and_assoc, and_left_comm, and_comm]
  have allEq (d : ℕ) :
      R.filter (fun p => order p = d) =
        S.filter (fun p => p % 24 = 13 ∧ p ∣ 4^m+1 ∧ order p = d) := by
    simp only [R, filter_filter, and_assoc, and_left_comm, and_comm]
  have part := filter_pairs_le R m.divisors order bad
  simp only [allEq, cleanEq, badEq] at part
  change (∑ d ∈ m.divisors, (S.filter (fun p =>
    p % 24 = 13 ∧ p ∣ 4^m+1 ∧ order p = d ∧ ¬ bad p)).card / 2) ≤ G at hGood
  change (S.filter (fun p => p % 24 = 13 ∧ p ∣ 4^m+1 ∧ bad p)).card ≤ _ at hBad
  have total := part.trans (Nat.add_le_add hGood hBad)
  have se := hPair.1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 total) _)
  exact se.trans (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R1_H2_R2
