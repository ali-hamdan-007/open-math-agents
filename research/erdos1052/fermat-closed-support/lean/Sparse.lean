import Lookup
import Mathlib.Data.Finset.Sort

open scoped BigOperators

namespace FermatEnum

/-- Subset masks and their products, pruning a partial mask as soon as its
product exceeds the limit. Known factors are positive. -/
def sparseSubsets (limit : ℕ) : List ℕ → List (Finset ℕ × ℕ)
  | [] => if 1 ≤ limit then [(∅,1)] else []
  | p :: ps =>
    let previous := sparseSubsets limit ps
    previous ++ previous.filterMap fun (U, prod) =>
      let value := p * prod
      if value ≤ limit then some (insert p U, value) else none

theorem mem_sparseSubsets {ps : List ℕ} {limit t : ℕ} {U : Finset ℕ}
    (hnd : ps.Nodup) (hpos : ∀ p ∈ ps, 0 < p) :
    (U,t) ∈ sparseSubsets limit ps ↔ U ⊆ ps.toFinset ∧ t = (∏ q ∈ U, q) ∧ t ≤ limit := by
  classical
  induction ps generalizing U t with
  | nil =>
    have he : U ⊆ ([] : List ℕ).toFinset ↔ U = ∅ := by simp
    rw [he]
    by_cases hl : 1 ≤ limit <;> simp_all [sparseSubsets]
  | cons p ps ih =>
    rw [List.nodup_cons] at hnd
    have hp : 0 < p := hpos p (List.mem_cons_self ..)
    have hps : ∀ q ∈ ps, 0 < q := fun q hq => hpos q (List.mem_cons_of_mem _ hq)
    have hpt : p ∉ ps.toFinset := by simpa using hnd.1
    rw [sparseSubsets, List.mem_append, List.toFinset_cons]
    constructor
    · rintro (hm | hm)
      · obtain ⟨hs, he, hb⟩ := (ih hnd.2 hps).mp hm
        exact ⟨hs.trans (Finset.subset_insert _ _), he, hb⟩
      · obtain ⟨⟨V,v⟩, hv, he⟩ := List.mem_filterMap.mp hm
        obtain ⟨hs, hpv, hb⟩ := (ih hnd.2 hps).mp hv
        have hpn : p ∉ V := fun hn => hpt (hs hn)
        dsimp at he
        split at he
        · rename_i hle
          have heq := Option.some.inj he
          obtain ⟨hr, hx⟩ := Prod.mk.inj heq
          subst U
          subst t
          exact ⟨Finset.insert_subset_insert p hs, by rw [Finset.prod_insert hpn, hpv], hle⟩
        · simp at he
    · rintro ⟨hs, he, hb⟩
      by_cases hpu : p ∈ U
      · right
        let V := U.erase p
        have hsub : V ⊆ ps.toFinset := by
          intro q hq
          have hx := hs (Finset.mem_of_mem_erase hq)
          exact (Finset.mem_insert.mp hx).resolve_left (Finset.ne_of_mem_erase hq)
        let v := ∏ q ∈ V, q
        have heq : p * v = t := (Finset.mul_prod_erase U id hpu).trans he.symm
        have hvl : v ≤ limit := (Nat.le_mul_of_pos_left v hp).trans (heq.le.trans hb)
        refine List.mem_filterMap.mpr ⟨(V,v), (ih hnd.2 hps).mpr ⟨hsub,rfl,hvl⟩, ?_⟩
        dsimp only
        rw [if_pos (heq.le.trans hb), heq]
        simp [V, Finset.insert_erase hpu]
      · left
        apply (ih hnd.2 hps).mpr
        exact ⟨fun q hq => (Finset.mem_insert.mp (hs hq)).resolve_left
          (fun h => hpu (h ▸ hq)), he, hb⟩

/-- The possible exponents are computed directly from the window and odd
multiplier. The final row test removes the rounding frontier. -/
def sparseExponents (base lower cutoff : ℕ) : List ℕ :=
  let lo := max 1 (lower / base).log2
  let hi := ((cutoff + 1) / base).log2
  List.range' lo (hi + 1 - lo)

private theorem sparseExponents_pos {base lower cutoff a : ℕ}
    (h : a ∈ sparseExponents base lower cutoff) : 1 ≤ a := by
  unfold sparseExponents at h
  exact (le_max_left _ _).trans (List.mem_range'_1.mp h).1

private theorem mem_sparseExponents {base lower cutoff a : ℕ}
    (hb : 0 < base) (ha : 1 ≤ a)
    (hl : lower < 2 ^ a * base) (hc : 2 ^ a * base ≤ cutoff + 1) :
    a ∈ sparseExponents base lower cutoff := by
  have hdivl : lower / base < 2 ^ a := (Nat.div_lt_iff_lt_mul hb).mpr hl
  have hlo : (lower / base).log2 ≤ a := by
    by_cases hzero : lower / base = 0
    · simp [hzero]
    · exact ((Nat.log2_lt hzero).mpr hdivl).le
  have hdivu : 2 ^ a ≤ (cutoff+1)/base := (Nat.le_div_iff_mul_le hb).mpr hc
  have hquot : (cutoff+1)/base ≠ 0 := (lt_of_lt_of_le (Nat.pow_pos (by decide)) hdivu).ne'
  have hhi := (Nat.le_log2 hquot).mpr hdivu
  exact List.mem_range'_1.mpr ⟨max_le ha hlo, by
    have := max_le ha hlo
    omega⟩

def fastCandidatesWhere (keep : ℕ → Bool) (K : Finset ℕ)
    (budget lower cutoff : ℕ) : List Candidate :=
  let maskProducts := sparseSubsets ((cutoff + 1) / 2) ((holes K).sort (· ≤ ·))
  maskProducts.flatMap fun (U, product) =>
    (List.range (budget + 1)).flatMap fun b =>
      let base := 3 ^ b * product
      (sparseExponents base lower cutoff).filterMap fun a =>
        let n := 2 ^ a * base - 1
        if lower ≤ n ∧ n ≤ cutoff ∧ n ∉ K ∧ keep n = true then some ⟨n,b,U⟩ else none

/-- The executable sparse list and the algebraic Finset enumerate the same
rows when known factors are positive. -/
theorem mem_fastCandidatesWhere_iff {keep : ℕ → Bool} {K : Finset ℕ}
    {budget lower cutoff : ℕ} {row : Candidate} (hK : ∀ q ∈ K, 0 < q) :
    row ∈ fastCandidatesWhere keep K budget lower cutoff ↔
      row ∈ candidates K budget lower cutoff ∧ keep row.value = true := by
  let ps := (holes K).sort (· ≤ ·)
  have hnd : ps.Nodup := Finset.sort_nodup _ _
  have hset : ps.toFinset = holes K := Finset.sort_toFinset _ _
  have hpos : ∀ q ∈ ps, 0 < q := by
    intro q hq
    have hh : q ∈ holes K := hset ▸ List.mem_toFinset.mpr hq
    exact hK q ((Finset.mem_filter.mp hh).1)
  have posProd (U : Finset ℕ) (hU : U ⊆ holes K) : 0 < ∏ q ∈ U, q :=
    Finset.prod_pos fun q hq => hK q ((Finset.mem_filter.mp (hU hq)).1)
  change row ∈ (sparseSubsets ((cutoff+1)/2) ps).flatMap _ ↔ _
  constructor
  · intro hr
    obtain ⟨⟨U,P⟩, hmask, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨b, hb, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨a, ha, hr⟩ := List.mem_filterMap.mp hr
    obtain ⟨hU,hP,_⟩ := (mem_sparseSubsets hnd hpos).mp hmask
    rw [hset] at hU
    dsimp at hr
    split at hr
    · rename_i hspan
      obtain rfl := (Option.some.inj hr).symm
      have hpow : 0 < 2 ^ a * (3 ^ b * P) := by
        rw [hP]
        exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.pow_pos (by decide)) (posProd U hU))
      have heq : 2 ^ a * (3 ^ b * P) - 1 + 1 = 2 ^ a * 3 ^ b * ∏ q ∈ U, q := by
        rw [Nat.sub_add_cancel hpow, Nat.mul_assoc, hP]
      exact ⟨candidate_mem_of_shape (sparseExponents_pos ha) (Nat.le_of_lt_succ (List.mem_range.mp hb))
        hU (posProd U hU) heq hspan.2.2.1 hspan.1 hspan.2.1, hspan.2.2.2⟩
    · simp at hr
  · rintro ⟨hr, hkeep⟩
    obtain ⟨⟨a, ha, _, hb, hU, heq⟩, hl, hc, hknown⟩ := mem_candidates_iff.mp hr
    let P := ∏ q ∈ row.children, q
    let base := 3 ^ row.cost * P
    have hP := posProd row.children hU
    have hbase : 0 < base := Nat.mul_pos (Nat.pow_pos (by decide)) hP
    have hp : 0 < 2 ^ a * base := Nat.mul_pos (Nat.pow_pos (by decide)) hbase
    have he : row.value = 2 ^ a * base - 1 := by simpa [base,P,Nat.mul_assoc] using heq
    have hpl : lower < 2 ^ a * base := by omega
    have hpc : 2 ^ a * base ≤ cutoff + 1 := by omega
    have hpow : 2 ≤ (2 : ℕ) ^ a := by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ha)
    have hPbase : P ≤ base := Nat.le_mul_of_pos_left P (Nat.pow_pos (by decide : 0 < (3:ℕ)))
    have hbound : P ≤ (cutoff+1)/2 := (Nat.le_div_iff_mul_le (by decide)).mpr
      (by
        rw [Nat.mul_comm P 2]
        exact (Nat.mul_le_mul hpow hPbase).trans hpc)
    have hmask : (row.children,P) ∈ sparseSubsets ((cutoff+1)/2) ps :=
      (mem_sparseSubsets hnd hpos).mpr ⟨hset.symm ▸ hU,rfl,hbound⟩
    refine List.mem_flatMap.mpr ⟨_,hmask,List.mem_flatMap.mpr ⟨row.cost,
      List.mem_range.mpr (Nat.lt_succ_of_le hb), List.mem_filterMap.mpr ⟨a,
        mem_sparseExponents hbase ha hpl hpc, ?_⟩⟩⟩
    dsimp only
    have hs : lower ≤ 2 ^ a * base - 1 ∧ 2 ^ a * base - 1 ≤ cutoff ∧
        2 ^ a * base - 1 ∉ K ∧ keep (2 ^ a * base - 1) = true :=
      he ▸ ⟨hl,hc,hknown,hkeep⟩
    rw [if_pos hs]
    cases row
    simp_all [base,P]

def fastCandidates (K : Finset ℕ) (budget lower cutoff : ℕ) : List Candidate :=
  fastCandidatesWhere (fun _ => true) K budget lower cutoff

theorem mem_fastCandidates_iff {K : Finset ℕ} {budget lower cutoff : ℕ} {row : Candidate}
    (hK : ∀ q ∈ K, 0 < q) :
    row ∈ fastCandidates K budget lower cutoff ↔ row ∈ candidates K budget lower cutoff := by
  simp [fastCandidates, mem_fastCandidatesWhere_iff hK]

def fastRetainedRows (K : Finset ℕ) (budget lower cutoff : ℕ) : List Candidate :=
  fastCandidatesWhere primeFilter K budget lower cutoff

theorem mem_fastRetainedRows_iff {K : Finset ℕ} {budget lower cutoff : ℕ} {row : Candidate}
    (hK : ∀ q ∈ K, 0 < q) :
    row ∈ fastRetainedRows K budget lower cutoff ↔
      row ∈ (candidates K budget lower cutoff).filter (fun r => primeFilter r.value) := by
  rw [fastRetainedRows, mem_fastCandidatesWhere_iff hK, Finset.mem_filter]

/-- Set-valued adapter for checked replay. The zero case is outside valid
search states and uses the original enumeration for unconditional equality. -/
def sparseGenerate (K : Finset ℕ) (budget lower cutoff : ℕ) : Finset Candidate :=
  if 0 ∈ K then retainedRows K budget lower cutoff
  else (fastRetainedRows K budget lower cutoff).toFinset

theorem sparseGenerate_eq (K : Finset ℕ) (budget lower cutoff : ℕ) :
    sparseGenerate K budget lower cutoff = retainedRows K budget lower cutoff := by
  unfold sparseGenerate
  split
  · rfl
  · rename_i hzero
    ext row
    rw [List.mem_toFinset]
    exact mem_fastRetainedRows_iff (fun q hq => Nat.pos_of_ne_zero (fun h => hzero (h ▸ hq)))

end FermatEnum
