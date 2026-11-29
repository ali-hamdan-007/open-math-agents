import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

namespace Graph199Alternating

open Finset
open scoped BigOperators

variable {U I : Type*} [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I]

def column (N : U → Finset I) (y : I) : Finset U :=
  univ.filter fun x => y ∈ N x

omit [DecidableEq U] in
theorem card_sum_columns (N : U → Finset I) :
    ∑ y : I, (column N y).card = ∑ x : U, (N x).card := by
  simp only [column, card_filter]
  rw [sum_comm]
  simp

omit [DecidableEq U] [Fintype I] in
private theorem column_mono {N C : U → Finset I} (hle : ∀ x, N x ⊆ C x) (y : I) :
    column N y ⊆ column C y := by
  intro x hx
  simp only [column, mem_filter, mem_univ, true_and] at hx ⊢
  exact hle x hx

/-- The fixed point of balanced bipartite degree-sum closure is complete under
the original row deficit and strict Hall hypotheses. Rows represent the smaller
part before padding. The additional summand 1 represents the universal dummy row. -/
theorem complete_of_closed_rows (N C : U → Finset I) (k α : ℕ)
    (hrows : Fintype.card U + 1 = α) (hcols : Fintype.card I = α)
    (horder : α ≤ 2*k+1)
    (hrow : ∀ x, (N x).card ≤ k+1)
    (hcol : ∀ y, k ≤ (column N y).card)
    (hhall : ∀ R : Finset U, R.Nonempty → R.card+1 ≤ (R.biUnion N).card)
    (hle : ∀ x, N x ⊆ C x)
    (hclosed : ∀ x y, y ∉ C x → (C x).card + (column C y).card + 1 ≤ α) :
    ∀ x, C x = univ := by
  let D := ∑ x : U, (k+1-(N x).card)
  let R := univ.filter fun x => C x ≠ univ
  let r := R.card
  have hD : D ≤ k := by
    have hE : α*k ≤ ∑ x : U, (N x).card := by
      rw [← card_sum_columns N, ← hcols]
      simpa using (sum_le_sum (s := (univ : Finset I)) fun y _ => hcol y)
    have heq : (∑ x : U, (N x).card) + D = Fintype.card U*(k+1) := by
      dsimp [D]
      rw [← sum_add_distrib]
      calc
        _ = ∑ _ : U, (k+1) := sum_congr rfl (fun x _ => Nat.add_sub_of_le (hrow x))
        _ = _ := by simp
    have hstep : Fintype.card U*(k+1) + (k+1) = α*k+α := by
      rw [← hrows]
      ring
    omega
  have hnonedge {x : U} (hx : x ∈ R) : ∃ y, y ∉ C x := by
    by_contra! hall
    exact (mem_filter.mp hx).2 (eq_univ_of_forall hall)
  have hdeficit {x : U} (hx : x ∈ R) : 1 ≤ k+1-(N x).card := by
    obtain ⟨y,hy⟩ := hnonedge hx
    have h1 := hclosed x y hy
    have h2 := card_le_card (hle x)
    have h3 := (hcol y).trans (card_le_card (column_mono hle y))
    omega
  have hsumR : (∑ x ∈ R, (k+1-(N x).card)) ≤ D := by
    exact sum_le_sum_of_subset_of_nonneg (subset_univ R) (by intros; omega)
  have hrle : r ≤ k := by
    have hrD : r ≤ ∑ x ∈ R, (k+1-(N x).card) := by
      simpa [r] using (sum_le_sum (s := R) fun x hx => hdeficit hx)
    omega
  by_contra! hn
  obtain ⟨x,hx⟩ := hn
  have hxR : x ∈ R := mem_filter.mpr ⟨mem_univ _,hx⟩
  have hR : R.Nonempty := ⟨x,hxR⟩
  have hrpos : 1 ≤ r := by simpa [r] using hR.card_pos
  have complement_subset (y : I) : univ \ R ⊆ column C y := by
    intro u hu
    have hfull : C u = univ := by
      by_contra h
      exact (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
    simp [column,hfull]
  have hcardComp : (univ \ R).card + r = Fintype.card U := by
    simpa [r] using card_sdiff_add_card_eq_card (subset_univ R)
  have hfloor (y : I) : Fintype.card U ≤ (column C y).card+r := by
    have h := card_le_card (complement_subset y)
    omega
  have hceil {u : U} (hu : u ∈ R) : (C u).card ≤ r := by
    obtain ⟨y,hy⟩ := hnonedge hu
    have h1 := hclosed u y hy
    have h2 := hfloor y
    omega
  have hextra {y : I} (hy : y ∈ R.biUnion N) :
      Fintype.card U+1 ≤ (column C y).card+r := by
    obtain ⟨u,hu,huy⟩ := mem_biUnion.mp hy
    have huu : u ∉ univ \ R := fun h => (mem_sdiff.mp h).2 hu
    have hyu : u ∈ column C y := by simp [column,hle u huy]
    have h : (univ \ R : Finset U) ⊂ column C y := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨complement_subset y,?_⟩
      intro he
      exact huu (he ▸ hyu)
    have hc := card_lt_card h
    omega
  have hceil' {u : U} (hu : u ∈ R) : (C u).card+1 ≤ r := by
    by_contra! h
    have heq : (C u).card = r := by have := hceil hu; omega
    have hsub : R.biUnion N ⊆ C u := by
      intro y hy
      by_contra hyn
      have h1 := hclosed u y hyn
      have h2 := hextra hy
      omega
    have h1 := hhall R hR
    have h2 := card_le_card hsub
    omega
  have hsum : r*(k+2-r) ≤ D := by
    calc
      r*(k+2-r) = ∑ _ ∈ R, (k+2-r) := by simp [r]
      _ ≤ ∑ x ∈ R, (k+1-(N x).card) := by
        apply sum_le_sum
        intro u hu
        have h1 := card_le_card (hle u)
        have h2 := hceil' hu
        omega
      _ ≤ _ := hsumR
  have hprod : k+1 ≤ r*(k+2-r) := by
    have heq : r*(k+2-r) = k+1+(r-1)*(k+1-r) := by
      have h1 : r-1+1 = r := by omega
      have h2 : (k+1-r)+r = k+1 := by omega
      have h3 : k+2-r = (k+1-r)+1 := by omega
      have h4 : r*(k+1-r) = (r-1)*(k+1-r) + (k+1-r) := by
        conv_lhs => arg 1; rw [← h1]
        ring
      rw [h3, mul_add, h4]
      omega
    omega
  omega

#print axioms complete_of_closed_rows
end Graph199Alternating
