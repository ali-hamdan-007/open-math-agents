import BlockPairs
import Mathlib.Data.List.Perm.Subperm
import Mathlib.GroupTheory.OrderOfElement

open Finset Polynomial
open scoped Classical

namespace Verify0822.OrdinaryRoots

/-! The three valuation lemmas and two weighted-product lemmas below are from
the ancestor reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R2.
The source uniqueness argument is credited there to npnelson, PR #46665. -/

theorem source_budget {a c s K : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : c≠0) (hK : K≠0) (hs : s∈S)
    (hpr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p)) :
    (2^a+1).factorization s + K.factorization s + (∑ p ∈ S,(1+p).factorization s) = 1 := by
  have h2 : ¬ s ∣ 2 := fun h => (hpr s hs).2
    (dvd_mul_of_dvd_left (h.trans (dvd_pow_self 2 ha.ne')) c)
  have hbase : ¬ s ∣ 2*(2^a*c) := fun h => ((hpr s hs).1.dvd_mul.mp h).elim h2 (hpr s hs).2
  have hprod : (∏ p ∈ S,p) ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hpr p hp).1.ne_zero
  have hsucc : (∏ p ∈ S, (1+p)) ≠ 0 := prod_ne_zero_iff.mpr fun p _ => by omega
  have one : (∏ p ∈ S,p).factorization s = 1 := by
    rw [Nat.factorization_prod (fun p hp => (hpr p hp).1.ne_zero), Finsupp.finsetSum_apply]
    rw [sum_congr rfl (fun p hp => by rw [(hpr p hp).1.factorization, Finsupp.single_apply])]
    simp [hs]
  have v := congrArg (fun n : ℕ => n.factorization s) bal
  change ((2^a+1)*K*(∏ p ∈ S, (1+p))).factorization s =
    (2*(2^a*c)*(∏ p ∈ S,p)).factorization s at v
  rw [Nat.factorization_mul (mul_ne_zero (by positivity) hK) hsucc,
    Nat.factorization_mul (by positivity : 2*(2^a*c)≠0) hprod,
    Nat.factorization_mul (by positivity : (2^a+1:ℕ)≠0) hK] at v
  simpa only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hbase, one, zero_add,
    Nat.factorization_prod_apply (g:=fun p : ℕ => 1+p) (fun _ _ => by omega)] using v

/-- A simple seed prime occurs once in the seed and never in a shift or the core factor. -/
theorem seed_source_exclusive {a c s K : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : c≠0) (hK : K≠0) (hs : s∈S)
    (hpr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p))
    (hd : s ∣ 2^a+1) :
    (2^a+1).factorization s = 1 ∧ ¬ s ∣ K ∧ ∀ p ∈ S, ¬ s ∣ 1+p := by
  have v := source_budget ha hc hK hs hpr bal
  have hp := (hpr s hs).1
  have pos := hp.factorization_pos_of_dvd (by positivity) hd
  refine ⟨by omega, ?_, ?_⟩
  · intro h
    have := hp.factorization_pos_of_dvd hK h
    omega
  · intro p hps h
    have low := single_le_sum (f:=fun q : ℕ => (1+q).factorization s) (fun _ _ => Nat.zero_le _) hps
    have pos' := hp.factorization_pos_of_dvd (by omega : 1+p≠0) h
    omega

theorem joint_core_budget {a c d K : ℕ} {S : Finset ℕ} (odd : Odd c)
    (hpr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p))
    (hd : d ∈ c.primeFactors) : (2^a+1).factorization d + (∑ p ∈ S, (1+p).factorization d) ≤ c.factorization d := by
  obtain ⟨prime, dvd, hc⟩ := Nat.mem_primeFactors.mp hd
  have hd2 : ¬d ∣ 2 := by
    intro h
    obtain rfl := (Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h
    obtain ⟨u,hu⟩ := odd
    obtain ⟨v,hv⟩ := dvd
    omega
  have hprod : (∏ p ∈ S,p) ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hpr p hp).1.ne_zero
  have hshift : (∏ p ∈ S,(1+p)) ≠ 0 := prod_ne_zero_iff.mpr fun p _ => by omega
  have simple : (∏ p ∈ S,p).factorization d = 0 := by
    rw [Nat.factorization_prod_apply (g:=fun p : ℕ => p) (fun p hp => (hpr p hp).1.ne_zero)]
    apply sum_eq_zero
    intro p hp
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    obtain rfl := (Nat.prime_dvd_prime_iff_eq prime (hpr p hp).1).mp h
    exact (hpr d hp).2 (dvd_mul_of_dvd_right dvd _)
  have div : (2^a+1)*(∏p∈S,(1+p)) ∣ 2*(2^a*c)*(∏p∈S,p) := by
    rw [←bal]
    exact ⟨K,by ring⟩
  have le := (Nat.factorization_le_iff_dvd (mul_ne_zero (by positivity) hshift) (by positivity)).mpr div d
  rw [Nat.factorization_mul (by positivity : 2^a+1≠0) hshift,Finsupp.add_apply] at le
  rw [Nat.factorization_prod_apply (g:=fun p : ℕ => 1+p) (fun _ _ => by omega),
      Nat.factorization_mul (by positivity : 2*(2^a*c) ≠ 0) hprod,
      Nat.factorization_mul (by decide : 2 ≠ 0) (by positivity : 2^a*c ≠ 0),
      Nat.factorization_mul (by positivity : 2^a ≠ 0) hc] at le
  simpa only [Finsupp.add_apply, simple, Nat.factorization_eq_zero_of_not_dvd hd2,
    Nat.factorization_eq_zero_of_not_dvd (fun h => hd2 (prime.dvd_of_dvd_pow h)),
    zero_add, add_zero] using le

theorem weight_mul (w : ℕ → Bool) {x y : ℕ} (hx:x≠0) (hy:y≠0) :
    (x*y).primeFactorsList.countP w=x.primeFactorsList.countP w+y.primeFactorsList.countP w := by
  have p := Nat.perm_primeFactorsList_mul hx hy
  simpa [List.countP_eq_length_filter] using (p.filter w).length_eq

theorem weight_prod (w : ℕ → Bool) (S : Finset ℕ) (f : ℕ → ℕ) (hf : ∀p∈S,f p≠0) :
    (∏p∈S,f p).primeFactorsList.countP w=∑p∈S,(f p).primeFactorsList.countP w := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp,sum_insert hp,weight_mul w (hf p (mem_insert_self _ _))
      (prod_ne_zero_iff.mpr (fun q hq=>hf q (mem_insert_of_mem hq))),
      ih (fun q hq=>hf q (mem_insert_of_mem hq))]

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
theorem ordinary_block_pairing {m c K : ℕ} {S : Finset ℕ}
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

#print axioms ordinary_block_pairing

private theorem seed_dvd_iff_pow {q d : ℕ} (odd : Odd d) :
    q ∣ 4^d+1 ↔ (-4 : ZMod q)^d = 1 := by
  rw [← ZMod.natCast_eq_zero_iff (4^d+1) q, Nat.cast_add, Nat.cast_pow]
  push_cast
  change (4 : ZMod q)^d+1=0 ↔ (-(4 : ZMod q))^d=1
  rw [odd.neg_pow]
  constructor <;> intro h <;> linear_combination -h

/-- A multiplicity-one prime in the seed belongs precisely to its exact-order block. -/
theorem simple_root_block_iff {m q d : ℕ} (mOdd : Odd m) (qp : q.Prime)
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

#print axioms simple_root_block_iff


/-- The retained multiplicity count is the number of ordinary roots of this exact order. -/
theorem ordinary_block_count {m c K d : ℕ} {S : Finset ℕ}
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
theorem ordinary_order_pairing {m c K : ℕ} {S : Finset ℕ}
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

#print axioms ordinary_block_count
#print axioms ordinary_order_pairing

/-! The product normalization is copied from the ancestor reduction
Erdos1052.erdos_1052.R2.H2.R3.H1.R3, which credits Progren's merged R1. -/
/-- Factorization of `σ*(2^a * c)` for positive `a` and odd `c`. -/
theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
      (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := by
  have hb : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h2c : ¬ 2 ∣ c := by obtain ⟨i, hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0, Nat.prime_two.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hfac]
  simp only [if_true, h2val, add_zero, Nat.add_comm 1 (2 ^ a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]



/-- The pairing comparison uses the same balance and exponent as the exact H2 target. -/
theorem ordinary_pairing_from_target_balance {a c : ℕ} {S : Finset ℕ}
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

#print axioms ordinary_pairing_from_target_balance

end Verify0822.OrdinaryRoots
