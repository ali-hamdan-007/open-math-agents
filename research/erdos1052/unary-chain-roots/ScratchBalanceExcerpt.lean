import ChainRootCertificates
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Logic.Relation

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3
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

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3

namespace OMA.E1052.SeedTree

open Finset

/-- The full identity, before assuming that the simple prime divides the seed. -/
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

/-- A simple vertex with a shift predecessor has only one such predecessor. -/
theorem source_parent_unique {s p q : ℕ} {S : Finset ℕ}
    (hB : (∑ t ∈ S,(1+t).factorization s) ≤ 1) (hs : s.Prime)
    (hp : p ∈ S) (hq : q ∈ S) (hdp : s ∣ 1+p) (hdq : s ∣ 1+q) : p=q := by
  by_contra h
  have sub : ({p,q} : Finset ℕ) ⊆ S := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  have cost := sum_le_sum_of_subset_of_nonneg (f:=fun t : ℕ => (1+t).factorization s)
    sub (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair h] at cost
  have cp := hs.factorization_pos_of_dvd (by omega : 1+p≠0) hdp
  have cq := hs.factorization_pos_of_dvd (by omega : 1+q≠0) hdq
  omega

end OMA.E1052.SeedTree

namespace OMA.E1052.SeedTree

/-- Paths starting at vertices with no incoming edge have disjoint endpoints
unless they start at the same vertex. No finiteness or acyclicity is needed. -/
theorem root_unique_of_reach {V : Type*} {E : V → V → Prop}
    (pred : ∀ {p q v}, E p v → E q v → p = q) {x y z : V}
    (hx : ∀ p, ¬ E p x) (hy : ∀ p, ¬ E p y)
    (left : Relation.ReflTransGen E x z) (right : Relation.ReflTransGen E y z) : x = y := by
  induction left with
  | refl =>
    rcases right.cases_tail with h | ⟨p, _, edge⟩
    · exact h
    · exact (hx p edge).elim
  | @tail p v _ edge ih =>
    rcases right.cases_tail with rfl | ⟨q, reach, edge'⟩
    · exact (hy p edge).elim
    · obtain rfl := pred edge edge'
      exact ih reach

theorem seed_roots_unique {a : ℕ} {S : Finset ℕ}
    (unique : ∀ s ∈ S, ∀ p ∈ S, ∀ q ∈ S, s ∣ 1+p → s ∣ 1+q → p=q)
    (exclusive : ∀ s ∈ S, s ∣ 2^a+1 → ∀ p ∈ S, ¬ s ∣ 1+p)
    {x y z : ↥S} (hx : x.val ∣ 2^a+1) (hy : y.val ∣ 2^a+1)
    (left : Relation.ReflTransGen (fun p s : ↥S => s.val ∣ 1+p.val) x z) (right : Relation.ReflTransGen (fun p s : ↥S => s.val ∣ 1+p.val) y z) :
    x = y :=
  root_unique_of_reach
    (fun {p q s} hp hq => Subtype.ext (unique s s.property p p.property q q.property hp hq))
    (fun p => exclusive x x.property hx p p.property)
    (fun p => exclusive y y.property hy p p.property) left right

end OMA.E1052.SeedTree

namespace OMA.E1052.SeedTree

open Finset

/-- For the unitary balance, the full descendant sets of distinct seed divisors are disjoint. -/
theorem distinct_seed_ancestors {a c K : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : c≠0) (hK : K≠0)
    (hpr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p))
    {x y z : ↥S} (hx : x.val ∣ 2^a+1) (hy : y.val ∣ 2^a+1)
    (left : Relation.ReflTransGen (fun p s : ↥S => s.val ∣ 1+p.val) x z) (right : Relation.ReflTransGen (fun p s : ↥S => s.val ∣ 1+p.val) y z) :
    x = y := by
  apply seed_roots_unique (a := a) (S := S) _ _ hx hy left right
  · intro s hs p hp q hq hps hqs
    have h := source_budget ha hc hK hs hpr bal
    exact source_parent_unique (by omega) (hpr s hs).1 hp hq hps hqs
  · exact fun _ hs hseed => (seed_source_exclusive ha hc hK hs hpr bal hseed).2.2

/-- Lift the exact natural-number edge relation of reduction #41943. -/
theorem lift_reach {S : Finset ℕ} {x z : ℕ} (hx : x ∈ S)
    (path : Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p) x z) :
    ∃ hz : z ∈ S, Relation.ReflTransGen (fun p s : ↥S => s.val ∣ 1+p.val) (⟨x,hx⟩ : ↥S) ⟨z,hz⟩ := by
  induction path with
  | refl => exact ⟨hx, .refl⟩
  | tail _ edge ih =>
    obtain ⟨_, prev⟩ := ih
    exact ⟨edge.1, prev.tail edge.2.2⟩

theorem registered_root_unique {a c K : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : c≠0) (hK : K≠0)
    (hpr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p))
    {x y z : ℕ} (hxs : x ∈ S) (hys : y ∈ S) (hx : x ∣ 2^a+1) (hy : y ∣ 2^a+1)
    (left : Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p) x z)
    (right : Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p) y z) :
    x = y := by
  obtain ⟨_, hleft⟩ := lift_reach hxs left
  obtain ⟨_, hright⟩ := lift_reach hys right
  exact congrArg Subtype.val (distinct_seed_ancestors ha hc hK hpr bal hx hy hleft hright)

end OMA.E1052.SeedTree

namespace Erdos1052.ChainRoots

open Finset OMA.E1052.SeedTree

variable {a c K : ℕ} {S : Finset ℕ}

private theorem support_of_factor {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hc : ¬p ∣ c)
    (pr : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S,q))
    (hd : p ∣ (2^a+1)*K*(∏ q ∈ S, (1+q))) : p ∈ S := by
  rw [bal] at hd
  have h2 : ¬p ∣ 2 := fun h => hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hbase : ¬p ∣ 2*(2^a*c) := by
    intro h
    rcases hp.dvd_mul.mp h with h | h
    · exact h2 h
    · rcases hp.dvd_mul.mp h with h | h
      · exact h2 (hp.dvd_of_dvd_pow h)
      · exact hc h
  obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp
    ((hp.dvd_mul.mp hd).resolve_left hbase)
  exact ((Nat.prime_dvd_prime_iff_eq hp (pr q hq).1).mp hpq) ▸ hq

private theorem support_of_seed {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hc : ¬p ∣ c)
    (pr : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S,q))
    (hd : p ∣ 2^a+1) : p ∈ S :=
  support_of_factor hp hodd hc pr bal (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)

private theorem support_of_shift {p q : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hc : ¬p ∣ c)
    (pr : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S,q))
    (hq : q ∈ S) (hd : p ∣ 1+q) : p ∈ S :=
  support_of_factor hp hodd hc pr bal
    (dvd_mul_of_dvd_right (hd.trans (dvd_prod_of_mem (fun t => 1+t) hq)) _)

private theorem square_in_core {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (ha : 0 < a) (hc : c ≠ 0) (hK : K ≠ 0)
    (pr : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S,q))
    (hseed : p^2 ∣ 2^a+1) : p ∣ c := by
  by_contra no
  have hd := (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)).trans hseed
  have hs := support_of_seed hp hodd no pr bal hd
  have hv := (seed_source_exclusive ha hc hK hs pr bal hd).1
  have hl := (hp.pow_dvd_iff_le_factorization (by positivity : 2^a+1 ≠ 0)).mp hseed
  omega

/-- The roots 61 and 16381 force at least two of three other seed paths to
hit the core before reaching 7, unless 7 itself belongs to the core. -/
theorem seed_30_core_cuts (ha : 0 < a) (hc : c ≠ 0) (hK : K ≠ 0)
    (pr : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S,q))
    (hd : 2^30+1 ∣ 2^a+1) :
    5 ∣ c ∧ (7 ∣ c ∨
      ((13 ∣ c ∨ 41 ∣ c) ∧
       (13 ∣ c ∨ 1321 ∣ c ∨ 661 ∣ c ∨ 331 ∣ c ∨ 83 ∣ c) ∧
       (41 ∣ c ∨ 1321 ∣ c ∨ 661 ∣ c ∨ 331 ∣ c ∨ 83 ∣ c))) := by
  refine ⟨square_in_core (by decide : Nat.Prime 5) (by decide) ha hc hK pr bal
    ((by decide : 5^2 ∣ 2^30+1).trans hd), ?_⟩
  by_cases h7 : 7 ∣ c
  · exact Or.inl h7
  apply Or.inr
  let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)
  have d13 : 13 ∣ 2^a+1 := (by decide : 13 ∣ 2^30+1).trans hd
  have d41 : 41 ∣ 2^a+1 := (by decide : 41 ∣ 2^30+1).trans hd
  have d1321 : 1321 ∣ 2^a+1 := (by decide : 1321 ∣ 2^30+1).trans hd
  have path13 (h : ¬13 ∣ c) : 13 ∈ S ∧ reaches 13 7 := by
    have hs := support_of_seed (by decide : Nat.Prime 13) (by decide) h pr bal d13
    have leaf := support_of_shift (by decide : Nat.Prime 7) (by decide) h7 pr bal hs (by decide)
    exact ⟨hs, .single ⟨leaf, by decide, by decide⟩⟩
  have path41 (h : ¬41 ∣ c) : 41 ∈ S ∧ reaches 41 7 := by
    have hs := support_of_seed (by decide : Nat.Prime 41) (by decide) h pr bal d41
    have leaf := support_of_shift (by decide : Nat.Prime 7) (by decide) h7 pr bal hs (by decide)
    exact ⟨hs, .single ⟨leaf, by decide, by decide⟩⟩
  have path1321 (h1 : ¬1321 ∣ c) (h2 : ¬661 ∣ c) (h3 : ¬331 ∣ c) (h4 : ¬83 ∣ c) :
      1321 ∈ S ∧ reaches 1321 7 := by
    have hs := support_of_seed (by norm_num : Nat.Prime 1321) (by decide) h1 pr bal d1321
    have h661 := support_of_shift (by norm_num : Nat.Prime 661) (by decide) h2 pr bal hs (by decide)
    have h331 := support_of_shift (by norm_num : Nat.Prime 331) (by decide) h3 pr bal h661 (by decide)
    have h83 := support_of_shift (by decide : Nat.Prime 83) (by decide) h4 pr bal h331 (by decide)
    have leaf := support_of_shift (by decide : Nat.Prime 7) (by decide) h7 pr bal h83 (by decide)
    have p1 : reaches 1321 661 := .single ⟨h661, by decide, by decide⟩
    have p2 : reaches 1321 331 := p1.tail ⟨h331, by decide, by decide⟩
    have p3 : reaches 1321 83 := p2.tail ⟨h83, by decide, by decide⟩
    exact ⟨hs, p3.tail ⟨leaf, by decide, by decide⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · by_contra! bad
    obtain ⟨s13,p13⟩ := path13 bad.1
    obtain ⟨s41,p41⟩ := path41 bad.2
    have eq := registered_root_unique ha hc hK pr bal s13 s41 d13 d41 p13 p41
    omega
  · by_contra! bad
    obtain ⟨s13,p13⟩ := path13 bad.1
    obtain ⟨s1321,p1321⟩ := path1321 bad.2.1 bad.2.2.1 bad.2.2.2.1 bad.2.2.2.2
    have eq := registered_root_unique ha hc hK pr bal s13 s1321 d13 d1321 p13 p1321
    omega
  · by_contra! bad
    obtain ⟨s41,p41⟩ := path41 bad.1
    obtain ⟨s1321,p1321⟩ := path1321 bad.2.1 bad.2.2.1 bad.2.2.2.1 bad.2.2.2.2
    have eq := registered_root_unique ha hc hK pr bal s41 s1321 d41 d1321 p41 p1321
    omega

/-- The root 1048573 forces 5 or 29 into the core, since both divide the
fourteenth seed and 29 + 1 supplies another factor of 5. -/
theorem seed_14_core_cut (ha : 0 < a) (hc : c ≠ 0) (hK : K ≠ 0)
    (pr : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S,q))
    (hd : 2^14+1 ∣ 2^a+1) : 5 ∣ c ∨ 29 ∣ c := by
  by_contra! bad
  have d5 : 5 ∣ 2^a+1 := (by decide : 5 ∣ 2^14+1).trans hd
  have d29 : 29 ∣ 2^a+1 := (by decide : 29 ∣ 2^14+1).trans hd
  have s5 := support_of_seed (by decide : Nat.Prime 5) (by decide) bad.1 pr bal d5
  have s29 := support_of_seed (by decide : Nat.Prime 29) (by decide) bad.2 pr bal d29
  exact (seed_source_exclusive ha hc hK s5 pr bal d5).2.2 29 s29 (by decide)

/-- Consequences of the exact target balance for three specified seed roots. -/
theorem seed_root_core_restrictions (ha : 0 < a) (hc : Odd c)
    (pr : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2^a*c)
    (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S,q)) :
    ((61 ∣ 2^a+1 ∨ 16381 ∣ 2^a+1) →
      5 ∣ c ∧ (7 ∣ c ∨
        ((13 ∣ c ∨ 41 ∣ c) ∧
         (13 ∣ c ∨ 1321 ∣ c ∨ 661 ∣ c ∨ 331 ∣ c ∨ 83 ∣ c) ∧
         (41 ∣ c ∨ 1321 ∣ c ∨ 661 ∣ c ∨ 331 ∣ c ∨ 83 ∣ c)))) ∧
    (1048573 ∣ 2^a+1 → 5 ∣ c ∨ 29 ∣ c) ∧
    (16381 ∣ 2^a+1 → 13 ∣ c) := by
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3.sigma_power_two_times ha hc] at bal
  have hk : (∏ p ∈ c.primeFactors, (1+p^c.factorization p)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ _ => by positivity
  exact ⟨fun h => seed_30_core_cuts ha hc.pos.ne' hk pr bal (seed_30_dvd h),
    fun h => seed_14_core_cut ha hc.pos.ne' hk pr bal (seed_14_dvd h),
    fun h => square_in_core (by decide : Nat.Prime 13) (by decide) ha hc.pos.ne' hk pr bal
      ((by decide : 13^2 ∣ 2^78+1).trans (seed_78_dvd h))⟩

end Erdos1052.ChainRoots

#print axioms Erdos1052.ChainRoots.seed_root_core_restrictions
