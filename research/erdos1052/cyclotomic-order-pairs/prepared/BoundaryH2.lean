import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R1_H2_R2

/-!
Each seed prime has no incoming shift. Outside the odd core, every odd prime
has at most one incoming shift. Truncating a dirty descent at its first
boundary edge therefore assigns distinct roots to distinct parents. The odd
core budgets pay for their parents and a possible boundary prime 3 outside
the core pays for at most one further parent.

The generic backwards path comparison follows the separate_sources argument
in the accepted reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R2.H2.R1.
The source and core budgets come from the ancestor LeafArithmetic.Forest
results, which credit npnelson and Rexarrior. The binary-core factorization
comes from the Progren ancestor reduction.
-/

open Finset Relation
open scoped Classical
open LeafArithmetic.Forest (seed_source_exclusive joint_core_budget)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3 (sigma_power_two_times)
namespace CyclotomicDirtyRoots

/-- Truncate a walk at its first entry into the exceptional vertices. -/
theorem first_exit {E : ℕ → ℕ → Prop} {bad : ℕ → Prop} {r y : ℕ}
    (walk : ReflTransGen E r y) :
    ReflTransGen (fun x z => E x z ∧ ¬bad z) r y ∨
    ∃ x z, ReflTransGen (fun a b => E a b ∧ ¬bad b) r x ∧ E x z ∧ bad z := by
  induction walk with
  | refl => exact Or.inl .refl
  | @tail _ z _ e ih =>
    rcases ih with h | h
    · by_cases hb : bad z
      · exact Or.inr ⟨_, _, h, e, hb⟩
      · exact Or.inl (h.tail ⟨e, hb⟩)
    · exact Or.inr h

/-- Distinct sources in a graph with unique predecessors have no common descendant. -/
theorem common_source {E : ℕ → ℕ → Prop} {r s v : ℕ}
    (root_r : ∀ x, ¬E x r) (root_s : ∀ x, ¬E x s)
    (unique : ∀ {x y z}, E x z → E y z → x = y)
    (path_r : ReflTransGen E r v) (path_s : ReflTransGen E s v) : r = s := by
  induction path_r with
  | refl =>
    rcases path_s.cases_tail with eq | ⟨p, _, e⟩
    · exact eq
    · exact (root_r p e).elim
  | tail _ edge ih =>
    rcases path_s.cases_tail with eq | ⟨p, w, e⟩
    · exact (root_s _ (eq ▸ edge)).elim
    · exact ih ((unique edge e).symm ▸ w)

/-- Charge dirty roots to predecessors of first boundary vertices. -/
theorem card_le_boundary_parents (roots parents : Finset ℕ)
    (E : ℕ → ℕ → Prop) (bad : ℕ → Prop)
    (hroot : ∀ r ∈ roots, ¬bad r ∧ ∀ x, ¬E x r)
    (unique : ∀ {x y z}, ¬bad z → E x z → E y z → x = y)
    (hparents : ∀ {x z}, E x z → bad z → x ∈ parents)
    (dirty : ∀ r ∈ roots, ∃ z, ReflTransGen E r z ∧ bad z) :
    roots.card ≤ parents.card := by
  classical
  let good := fun x z => E x z ∧ ¬bad z
  have witness (r) (hr : r ∈ roots) : ∃ x ∈ parents, ReflTransGen good r x := by
    obtain ⟨z, w, hz⟩ := dirty r hr
    rcases first_exit (bad := bad) w with h | ⟨x,z',w',e,hz'⟩
    · rcases h.cases_tail with eq | ⟨_,_,e⟩
      · exact ((hroot r hr).1 (eq ▸ hz)).elim
      · exact (e.2 hz).elim
    · exact ⟨x, hparents e hz', w'⟩
  choose f mem walk using witness
  let g : roots → parents := fun r => ⟨f r r.property, mem r r.property⟩
  apply Finset.card_le_card_of_injective (f := g)
  intro x y he
  have he' : f x x.property = f y y.property := congrArg Subtype.val he
  apply Subtype.ext
  exact common_source (E := good) (fun t et => (hroot x x.property).2 t et.1)
    (fun t et => (hroot y y.property).2 t et.1) (fun e e' => unique e.2 e.1 e'.1)
    (walk x x.property) (he' ▸ walk y y.property)
theorem parent_count_le (q : ℕ) (hq : q.Prime) (S : Finset ℕ) :
    (S.filter (fun p => q ∣ 1+p)).card ≤ ∑ p ∈ S, (1+p).factorization q := by
  calc
    _ = ∑ p ∈ S, (if q ∣ 1+p then 1 else 0 : ℕ) := by simp
    _ ≤ _ := ?_
  apply sum_le_sum
  intro p _
  split_ifs with h
  · exact hq.factorization_pos_of_dvd (by omega) h
  · exact Nat.zero_le _

theorem outside_budget {a c K q : ℕ} {S : Finset ℕ} (hc : c ≠ 0)
    (pr : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c)
    (balance : (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p))
    (hq : q.Prime) (h2 : q ≠ 2) (hqc : ¬q ∣ c) :
    (∑ p ∈ S, (1+p).factorization q) ≤ 1 := by
  have shift : (∏ p ∈ S, (1+p)) ∣ 2*(2^a*c)*(∏ p ∈ S,p) := by
    rw [←balance]
    exact dvd_mul_left _ _
  have nz : ∀ p ∈ S, p ≠ 0 := fun p hp => (pr p hp).1.ne_zero
  have ns : ∀ p : ℕ, p ∈ S → 1+p ≠ 0 := fun _ _ => by omega
  have cp := Nat.pos_of_ne_zero hc
  have f := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr ns)
    (mul_ne_zero (by positivity) (prod_ne_zero_iff.mpr nz))).mpr shift q
  have hn2 : ¬ q ∣ 2 := fun d => h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp d)
  have hnb : ¬ q ∣ 2*(2^a*c) := by
    rw [hq.dvd_mul, hq.dvd_mul]
    exact fun h => h.elim hn2 (fun h' => h'.elim (fun t => hn2 (hq.dvd_of_dvd_pow t)) hqc)
  rw [Nat.factorization_prod_apply ns,
    Nat.factorization_mul (by positivity : 2*(2^a*c) ≠ 0) (prod_ne_zero_iff.mpr nz),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnb, zero_add,
    Nat.factorization_prod_apply nz] at f
  refine f.trans ?_
  rw [sum_congr rfl (fun p hp => by rw [(pr p hp).1.factorization, Finsupp.single_apply])]
  rw [Finset.sum_boole]
  exact card_le_one.mpr (fun p hp s hs => (mem_filter.mp hp).2.trans (mem_filter.mp hs).2.symm)

theorem dirty_normalized {a c K : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (odd : Odd c) (hK : K ≠ 0)
    (pr : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c)
    (balance : (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p)) :
    let E := fun (p q : ℕ) => p ∈ S ∧ q.Prime ∧ q ≠ 2 ∧ q ∣ 1+p
    (S.filter (fun r => r%24=13 ∧ r ∣ 2^a+1 ∧
      ∃ q, ReflTransGen E r q ∧ (q ∣ c ∨ q = 3))).card ≤
      (∑ q ∈ c.primeFactors, c.factorization q) + 1 := by
  classical
  intro E
  let bad := fun (q : ℕ) => q ∣ c ∨ q = 3
  let R := S.filter (fun r => r%24=13 ∧ r ∣ 2^a+1 ∧ ∃ q, ReflTransGen E r q ∧ bad q)
  let P := fun (q : ℕ) => S.filter (fun p => q ∣ 1+p)
  let C := c.primeFactors.biUnion P
  let T := if 3 ∣ c then ∅ else P 3
  have parentBound : R.card ≤ (C ∪ T).card := by
    apply card_le_boundary_parents R (C ∪ T) E bad
    · intro r hr
      obtain ⟨rs, hrmod, hrseed, _⟩ := mem_filter.mp hr
      constructor
      · rintro (hd | rfl)
        · exact (pr r rs).2 (dvd_mul_of_dvd_right hd _)
        · norm_num at hrmod
      · intro x hx
        exact (seed_source_exclusive ha odd.pos.ne' hK rs pr balance hrseed).2.2 x hx.1 hx.2.2.2
    · intro x y z clean ex ey
      have nc : ¬ z ∣ c := fun t => clean (Or.inl t)
      have bound := (parent_count_le z ex.2.1 S).trans
        (outside_budget odd.pos.ne' pr balance ex.2.1 ex.2.2.1 nc)
      exact card_le_one.mp bound _ (mem_filter.mpr ⟨ex.1,ex.2.2.2⟩) _
        (mem_filter.mpr ⟨ey.1,ey.2.2.2⟩)
    · intro x z edge hz
      have toCore (hd : z ∣ c) : x ∈ C := mem_biUnion.mpr
        ⟨z, Nat.mem_primeFactors.mpr ⟨edge.2.1,hd,odd.pos.ne'⟩,
          mem_filter.mpr ⟨edge.1,edge.2.2.2⟩⟩
      rcases hz with hd | rfl
      · exact mem_union_left _ (toCore hd)
      · by_cases h3 : 3 ∣ c
        · exact mem_union_left _ (toCore h3)
        · apply mem_union_right
          simpa [T,h3,P] using And.intro edge.1 edge.2.2.2
    · intro r hr
      exact (mem_filter.mp hr).2.2.2
  have coreBound : C.card ≤ ∑ q ∈ c.primeFactors, c.factorization q := by
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro q hq
    have h := joint_core_budget odd pr balance hq
    exact (parent_count_le q (Nat.prime_of_mem_primeFactors hq) S).trans (by omega)
  have otherBound : T.card ≤ 1 := by
    dsimp [T]
    split_ifs with h
    · simp
    · exact (parent_count_le 3 Nat.prime_three S).trans
        (outside_budget odd.pos.ne' pr balance Nat.prime_three (by decide) h)
  exact parentBound.trans ((card_union_le C T).trans (Nat.add_le_add coreBound otherBound))

theorem target_bound (c : ℕ) (odd : Odd c) (a : ℕ) (S : Finset ℕ) :
    let b := 2^a*c
    let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
    let reaches := ReflTransGen (fun p q : ℕ => p ∈ S ∧ q.Prime ∧ q ≠ 2 ∧ q ∣ 1+p)
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1+p)) = (2*b) * (∏ p ∈ S, p) →
    a % 4 = 2 →
    (S.filter (fun p => p % 24 = 13 ∧ p ∣ 4^(a/2)+1 ∧
      ∃ q : ℕ, reaches p q ∧ (q ∣ c ∨ q = 3))).card ≤ c.primeFactorsList.length + 1 := by
  intro b u reaches pr bal am
  have apos : 0<a := by omega
  have eq : 2^a = 4^(a/2) := by
    calc
      _ = 2^(2*(a/2)) := by congr 1; omega
      _ = _ := by rw [pow_mul]; norm_num
  dsimp [u,b] at bal
  rw [sigma_power_two_times apos odd] at bal
  have h := dirty_normalized apos odd
    (prod_ne_zero_iff.mpr (fun p (_ : p ∈ c.primeFactors) => by positivity)) pr bal
  have cnt := List.sum_toFinset_count_eq_length c.primeFactorsList
  simp only [Nat.toFinset_factors, Nat.primeFactorsList_count_eq] at cnt
  rw [eq, cnt] at h
  exact h

end CyclotomicDirtyRoots

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R1_H2_R2.H2 :=
  CyclotomicDirtyRoots.target_bound

