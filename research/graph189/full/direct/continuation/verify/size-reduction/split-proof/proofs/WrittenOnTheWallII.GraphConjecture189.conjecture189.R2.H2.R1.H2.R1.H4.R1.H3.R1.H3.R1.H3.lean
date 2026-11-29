import OMAReductions.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
-- Written on the Wall II, Graph 189. Integration by @ali-hamdan-007.
-- R2 by @carl2sheriff, with R1 path and metric arguments by
-- @computerfreak97 (PR 2971) and philipsaint's Dirac formalization.
-- Sources and credits are in github.com/ali-hamdan-007/open-math-agents,
-- research/parallel-lean-results, research/graph189/full/direct/continuation.
-- Source module Graph189CutSides
section
namespace Graph189CutSides
open Finset SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
theorem walk_exits (P : V → Prop) {x y : V} (p : G.Walk x y) (hx : P x) (hy : ¬ P y) :
    ∃ u v, P u ∧ ¬ P v ∧ G.Adj u v ∧ v ∈ p.support := by
  classical
  induction p with
  | nil => exact (hy hx).elim
  | @cons x t y e p ih =>
    by_cases ht : P t
    · obtain ⟨u,v,hu,hv,huv,hm⟩ := ih ht hy
      exact ⟨u,v,hu,hv,huv, List.mem_cons_of_mem _ hm⟩
    · exact ⟨x,t,hx,ht,e, List.mem_cons_of_mem _ p.start_mem_support⟩
structure CutSides (G : SimpleGraph V) (A B S : Finset V) : Prop where
  left_nonempty : A.Nonempty
  right_nonempty : B.Nonempty
  apart : Disjoint A B
  left_cut : Disjoint A S
  right_cut : Disjoint B S
  cover : ∀ u, u ∈ A ∨ u ∈ B ∨ u ∈ S
  no_cross : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v
namespace CutSides
variable {A B S : Finset V} (sides : CutSides G A B S)
include sides
theorem swap : CutSides G B A S where
  left_nonempty := sides.right_nonempty
  right_nonempty := sides.left_nonempty
  apart := sides.apart.symm
  left_cut := sides.right_cut
  right_cut := sides.left_cut
  cover u := by rcases sides.cover u with h | h | h <;> tauto
  no_cross v hv u hu h := sides.no_cross u hu v hv h.symm
theorem meets {x y : V} (hx : x ∈ A) (hy : y ∈ B) (p : G.Walk x y) :
    ∃ i ∈ S, i ∈ p.support := by
  obtain ⟨u,v,hu,hv,huv,hm⟩ :=
    walk_exits (· ∈ A) p hx (fun ha => disjoint_left.mp sides.apart ha hy)
  rcases sides.cover v with h | h | h
  · exact (hv h).elim
  · exact (sides.no_cross u hu v h huv).elim
  · exact ⟨v,h,hm⟩
variable [DecidableEq V]
theorem contact {i : V}
    (restore : (G.induce {u : V | u ∉ S.erase i}).Connected) :
    ∃ a ∈ A, G.Adj a i := by
  classical
  obtain ⟨x,hx⟩ := sides.left_nonempty
  obtain ⟨y,hy⟩ := sides.right_nonempty
  let T : Set V := {u : V | u ∉ S.erase i}
  have hxt : x ∈ T := fun h => disjoint_left.mp sides.left_cut hx (mem_erase.mp h).2
  have hyt : y ∈ T := fun h => disjoint_left.mp sides.right_cut hy (mem_erase.mp h).2
  obtain ⟨p⟩ := restore (⟨x,hxt⟩ : T) (⟨y,hyt⟩ : T)
  obtain ⟨u,v,hu,hv,edge,_⟩ := walk_exits (G := G.induce T) (fun t : T => t.val ∈ A)
    p hx (fun h => disjoint_left.mp sides.apart h hy)
  have adj : G.Adj u.val v.val := edge
  rcases sides.cover v.val with h | h | h
  · exact (hv h).elim
  · exact (sides.no_cross u.val hu v.val h adj).elim
  · have eq : v.val = i := by
      by_contra ne
      exact v.property (mem_erase.mpr ⟨ne,h⟩)
    exact ⟨u.val,hu,eq ▸ adj⟩
theorem contacts_of_minimum
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {u : V | u ∉ T}).Connected)
    {i : V} (hi : i ∈ S) :
    (∃ a ∈ A, G.Adj a i) ∧ (∃ b ∈ B, G.Adj b i) := by
  have h := smaller (S.erase i) (card_erase_lt_of_mem hi)
  exact ⟨sides.contact h, sides.swap.contact h⟩
end CutSides
end Graph189CutSides
end
-- Source module Graph189R1Metric
section
open SimpleGraph
open scoped BigOperators
namespace OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
lemma degree_pair [DecidableRel G.Adj] [Nontrivial V] (x y : V) (hne : x ≠ y) :
    secondSmallestDegree G ≤ G.degree x ∨ secondSmallestDegree G ≤ G.degree y := by
  classical
  let ds := degreeSequence G
  have hlen : 2 ≤ ds.length := by
    simpa [ds, degreeSequence] using Nat.succ_le_of_lt (Fintype.one_lt_card (α := V))
  obtain ⟨a,b,l,heq⟩ : ∃ a b l, ds = a :: b :: l := by
    cases h : ds with
    | nil => simp [h] at hlen
    | cons a tail =>
      cases hh : tail with
      | nil => simp [h, hh] at hlen
      | cons b l => exact ⟨a,b,l,rfl⟩
  have hs : ds.Pairwise (· ≤ ·) := by simp [ds, degreeSequence]
  rw [heq] at hs
  have hlow : ∀ t ∈ l, b ≤ t := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1
  have hnil : l.filter (fun t => decide (t < b)) = [] := by
    simpa [List.filter_eq_nil_iff] using hlow
  have hct : (ds.filter (fun t => decide (t < b))).length ≤ 1 := by
    rw [heq]
    by_cases h : a < b <;> simp [h,hnil]
  have hcoeds : (↑ds : Multiset ℕ) = Finset.univ.val.map (fun v : V => G.degree v) := by
    simp [ds, degreeSequence]
  let low := Finset.univ.filter (fun v : V => G.degree v < b)
  have hl : low.card ≤ 1 := by
    change (Multiset.filter (fun t => G.degree t < b) Finset.univ.val).card ≤ 1
    have hct' : (Multiset.filter (fun t => t < b) (↑ds : Multiset ℕ)).card ≤ 1 := hct
    rw [hcoeds, Multiset.filter_map, Multiset.card_map] at hct'
    exact hct'
  have hb : secondSmallestDegree G = b := by
    change ds.getD 1 0 = b
    simp [heq]
  rw [hb]
  by_contra! h
  exact hne (Finset.card_le_one.mp hl x (by simpa [low] using h.1) y (by simpa [low] using h.2))
lemma geodesic (hc : G.Connected) {a b : V} (p : G.Walk a b) (hp : p.length = G.dist a b)
    (i j : ℕ) (hle : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = j - i := by
  have hseg := dist_le ((p.drop i).take (j-i))
  rw [Walk.take_length, Walk.drop_length, Walk.drop_getVert, Nat.add_sub_of_le hle] at hseg
  have hfirst := dist_le (p.take i)
  have hlast := dist_le (p.drop j)
  rw [Walk.take_length] at hfirst
  rw [Walk.drop_length] at hlast
  have ht1 := hc.dist_triangle (u := a) (v := p.getVert i) (w := p.getVert j)
  have ht2 := hc.dist_triangle (u := a) (v := p.getVert j) (w := b)
  omega
lemma order_bound [Nonempty V] [DecidableRel G.Adj] (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree) :
    Fintype.card V ≤ (G.minDegree + 1) * (G.secondSmallestDegree + 1) := by
  classical
  obtain ⟨r,hr⟩ := G.exists_minimal_degree_vertex
  let B := insert r (G.neighborFinset r)
  let E (x : V) := Finset.univ.filter (fun y => Even (G.dist x y))
  have hcover : Finset.univ ⊆ B.biUnion E := by
    intro x _
    apply Finset.mem_biUnion.mpr
    by_cases h : Even (G.dist r x)
    · exact ⟨r, Finset.mem_insert_self _ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    · obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist r x
      rw [Nat.even_iff] at h
      have hl : 1 ≤ p.length := by omega
      have ha := geodesic hc p hp 0 1 (by decide) hl
      rw [p.getVert_zero] at ha
      have hx := geodesic hc p hp 1 p.length hl (le_refl _)
      rw [p.getVert_length] at hx
      refine ⟨p.getVert 1, Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr
        (dist_eq_one_iff_adj.mp ha)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [Nat.even_iff]
      omega
  have hsize : B.card = G.minDegree + 1 := by
    simp only [B, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self _),
      card_neighborFinset_eq_degree, hr]
  calc
    Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
    _ ≤ (B.biUnion E).card := Finset.card_le_card hcover
    _ ≤ B.card * (G.secondSmallestDegree + 1) := Finset.card_biUnion_le_card_mul _ _ _ fun x _ =>
      by simpa only [E,distEven,Nat.add_comm 1] using hb x
    _ = _ := by rw [hsize]
private def closedIndicator (n : ℕ) : ℕ := if n ≤ 1 then 1 else 0
private def evenIndicator (n : ℕ) : ℕ := if n % 2 = 0 then 1 else 0
lemma dist_le_one_count [DecidableRel G.Adj] (hc : G.Connected) (x : V) :
    (∑ y : V, (if G.dist x y ≤ 1 then 1 else 0 : ℕ)) = G.degree x + 1 := by
  classical
  rw [← Finset.card_filter]
  have he : Finset.univ.filter (fun y => G.dist x y ≤ 1) = insert x (G.neighborFinset x) := by
    ext y
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,mem_neighborFinset]
    constructor
    · intro hd
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with h | h
      · exact Or.inl ((hc.dist_eq_zero_iff.mp h).symm)
      · exact Or.inr (dist_eq_one_iff_adj.mp h)
    · rintro (rfl | h)
      · simp
      · exact (dist_eq_one_iff_adj.mpr h).le
  rw [he,Finset.card_insert_of_notMem (G.notMem_neighborFinset_self _), card_neighborFinset_eq_degree]
section Five
variable (hc : G.Connected) (v : ℕ → V)
variable (hg : ∀ i j : ℕ, i ≤ j → j ≤ 5 → G.dist (v i) (v j) = j-i)
include hc hg in
lemma profile_bounds (y : V) (i j : ℕ) (hi : i ≤ j) (hj : j ≤ 5) :
    G.dist (v i) y ≤ G.dist (v j) y + (j-i) ∧
    G.dist (v j) y ≤ G.dist (v i) y + (j-i) ∧ j-i ≤ G.dist (v i) y + G.dist (v j) y := by
  have h₁ := hc.dist_triangle (u := v i) (v := v j) (w := y)
  have h₂ := hc.dist_triangle (u := v j) (v := v i) (w := y)
  have h₃ := hc.dist_triangle (u := v i) (v := y) (w := v j)
  rw [SimpleGraph.dist_comm (u := v j) (v := v i)] at h₂
  rw [SimpleGraph.dist_comm (u := y) (v := v j)] at h₃
  rw [hg i j hi hj] at h₁ h₂ h₃
  omega
private lemma sum_evenIndicator [DecidableRel G.Adj] (hb : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1) (x : V) :
    ∑ y : V, evenIndicator (G.dist x y) ≤ G.secondSmallestDegree + 1 := by
  classical
  simpa only [evenIndicator,distEven,Finset.card_filter,Nat.even_iff] using hb x
include hc hg in
lemma low_bad_left [DecidableRel G.Adj]
    (hb : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1)
    (hs3 : G.secondSmallestDegree ≤ G.degree (v 3))
    (hs5 : G.secondSmallestDegree ≤ G.degree (v 5))
    (x : V) (hx0 : G.dist (v 0) x ≤ 1)
    (hx2 : G.dist (v 2) x = 3) (hx3 : G.dist (v 3) x = 3) : G.degree x < G.secondSmallestDegree := by
  classical
  have h5x := profile_bounds hc v hg x 0 5 (by decide) (by decide)
  norm_num1 at h5x
  let B (a y : V) := closedIndicator (G.dist a y)
  let E (i : ℕ) (y : V) := evenIndicator (G.dist (v i) y)
  have hpoint (y : V) : B x y + B (v 3) y + B (v 5) y ≤ E 0 y + E 1 y + E 2 y := by
    have h01 := profile_bounds hc v hg y 0 1 (by decide) (by decide)
    have h12 := profile_bounds hc v hg y 1 2 (by decide) (by decide)
    have h03 := profile_bounds hc v hg y 0 3 (by decide) (by decide)
    have h05 := profile_bounds hc v hg y 0 5 (by decide) (by decide)
    have h23 := profile_bounds hc v hg y 2 3 (by decide) (by decide)
    have h25 := profile_bounds hc v hg y 2 5 (by decide) (by decide)
    have h35 := profile_bounds hc v hg y 3 5 (by decide) (by decide)
    norm_num1 at h01 h12 h03 h05 h23 h25 h35
    have h0 := hc.dist_triangle (u := v 0) (v := x) (w := y)
    have h2 := hc.dist_triangle (u := v 2) (v := y) (w := x)
    have h3 := hc.dist_triangle (u := v 3) (v := y) (w := x)
    have h5 := hc.dist_triangle (u := v 5) (v := y) (w := x)
    rw [SimpleGraph.dist_comm (u := y) (v := x)] at h2 h3 h5
    dsimp only [B,E,closedIndicator,evenIndicator]
    split_ifs <;> omega
  have hstrict : B x (v 0) + B (v 3) (v 0) + B (v 5) (v 0) <
      E 0 (v 0) + E 1 (v 0) + E 2 (v 0) := by
    rw [SimpleGraph.dist_comm] at hx0
    have h1 := hg 0 1 (by decide) (by decide)
    have h2 := hg 0 2 (by decide) (by decide)
    have h3 := hg 0 3 (by decide) (by decide)
    have h5 := hg 0 5 (by decide) (by decide)
    rw [SimpleGraph.dist_comm] at h1 h2 h3 h5
    norm_num [B,E,closedIndicator,evenIndicator,hx0,h1,h2,h3,h5]
  have ht := Finset.sum_lt_sum (s := (Finset.univ : Finset V))
    (f := fun y => B x y + B (v 3) y + B (v 5) y) (g := fun y => E 0 y + E 1 y + E 2 y)
    (fun y _ => hpoint y) ⟨v 0,Finset.mem_univ _,hstrict⟩
  have hB (a : V) : ∑ y : V, B a y = G.degree a + 1 := dist_le_one_count hc a
  have he (i : ℕ) : ∑ y : V, E i y ≤ G.secondSmallestDegree + 1 := sum_evenIndicator hb (v i)
  simp only [Finset.sum_add_distrib,hB] at ht
  have he0 := he 0
  have he1 := he 1
  have he2 := he 2
  omega
include hc hg in
lemma exists_bad [DecidableRel G.Adj] (hb : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1)
    (hs0 : G.secondSmallestDegree ≤ G.degree (v 0)) (hs5 : G.secondSmallestDegree ≤ G.degree (v 5)) :
    ∃ x, (G.dist (v 0) x ≤ 1 ∨ G.dist (v 5) x ≤ 1) ∧
      G.dist (v 2) x = 3 ∧ G.dist (v 3) x = 3 := by
  classical
  let B (i : ℕ) (y : V) := closedIndicator (G.dist (v i) y)
  let E (i : ℕ) (y : V) := evenIndicator (G.dist (v i) y)
  by_contra hno
  have hpoint (y : V) : B 0 y + B 5 y ≤ E 2 y + E 3 y := by
    have hneg : ¬((G.dist (v 0) y ≤ 1 ∨ G.dist (v 5) y ≤ 1) ∧
        G.dist (v 2) y = 3 ∧ G.dist (v 3) y = 3) := fun h => hno ⟨y,h⟩
    have h02 := profile_bounds hc v hg y 0 2 (by decide) (by decide)
    have h03 := profile_bounds hc v hg y 0 3 (by decide) (by decide)
    have h05 := profile_bounds hc v hg y 0 5 (by decide) (by decide)
    have h23 := profile_bounds hc v hg y 2 3 (by decide) (by decide)
    have h25 := profile_bounds hc v hg y 2 5 (by decide) (by decide)
    have h35 := profile_bounds hc v hg y 3 5 (by decide) (by decide)
    norm_num1 at h02 h03 h05 h23 h25 h35
    dsimp only [B,E,closedIndicator,evenIndicator]
    split_ifs <;> omega
  have hstrict : B 0 (v 2) + B 5 (v 2) < E 2 (v 2) + E 3 (v 2) := by
    have h0 := hg 0 2 (by decide) (by decide)
    have h3 := hg 2 3 (by decide) (by decide)
    have h5 := hg 2 5 (by decide) (by decide)
    rw [SimpleGraph.dist_comm] at h3 h5
    norm_num [B,E,closedIndicator,evenIndicator,h0,h3,h5]
  have ht := Finset.sum_lt_sum (s := (Finset.univ : Finset V))
    (f := fun y => B 0 y + B 5 y) (g := fun y => E 2 y + E 3 y)
    (fun y _ => hpoint y) ⟨v 2,Finset.mem_univ _,hstrict⟩
  have hB (i : ℕ) : ∑ y : V, B i y = G.degree (v i) + 1 := dist_le_one_count hc (v i)
  have he (i : ℕ) : ∑ y : V, E i y ≤ G.secondSmallestDegree + 1 := sum_evenIndicator hb (v i)
  simp only [Finset.sum_add_distrib,hB] at ht
  have he2 := he 2
  have he3 := he 3
  omega
include hc hg in
lemma five_low [DecidableRel G.Adj] (hb : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1)
    (hs : ∀ i ∈ ([0,2,3,5] : List ℕ), G.secondSmallestDegree ≤ G.degree (v i)) :
    ∃ x, G.degree x < G.secondSmallestDegree ∧ G.dist (v 2) x = 3 ∧ G.dist (v 3) x = 3 := by
  obtain ⟨x,hnear,hx2,hx3⟩ := exists_bad hc v hg hb (hs 0 (by decide)) (hs 5 (by decide))
  refine ⟨x,?_,hx2,hx3⟩
  rcases hnear with hn | hn
  · exact low_bad_left hc v hg hb (hs 3 (by decide)) (hs 5 (by decide)) x hn hx2 hx3
  · let w (i : ℕ) := v (5-i)
    have hw (i j : ℕ) (hij : i ≤ j) (hj : j ≤ 5) : G.dist (w i) (w j) = j-i := by
      dsimp only [w]
      rw [SimpleGraph.dist_comm, hg _ _ (by omega) (by omega)]
      omega
    exact low_bad_left hc w hw hb (hs 2 (by decide)) (hs 0 (by decide)) x hn hx3 hx2
end Five
lemma five_hits_low [Nontrivial V] [DecidableRel G.Adj] (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1) (v : ℕ → V)
    (hg : ∀ i j : ℕ, i ≤ j → j ≤ 5 → G.dist (v i) (v j) = j-i) :
    ∃ i ∈ ([0,2,3,5] : List ℕ), G.degree (v i) < G.secondSmallestDegree := by
  classical
  by_contra! hs
  obtain ⟨x,hx,_,_⟩ := five_low hc v hg hb hs
  have bad (y : V) (hn : G.dist (v 0) y ≤ 1 ∨ G.dist (v 5) y ≤ 1)
      (hy2 : G.dist (v 2) y = 3) (hy3 : G.dist (v 3) y = 3) : y = x := by
    have hy : G.degree y < G.secondSmallestDegree := by
      rcases hn with hn | hn
      · exact low_bad_left hc v hg hb (hs 3 (by decide)) (hs 5 (by decide)) y hn hy2 hy3
      · let w (i : ℕ) := v (5-i)
        have hw (i j : ℕ) (hi : i ≤ j) (hj : j ≤ 5) : G.dist (w i) (w j) = j-i := by
          dsimp only [w]
          rw [SimpleGraph.dist_comm, hg _ _ (by omega) (by omega)]
          omega
        exact low_bad_left hc w hw hb (hs 2 (by decide)) (hs 0 (by decide)) y hn hy3 hy2
    by_contra h
    have h' := degree_pair (G := G) y x h
    omega
  let B (i : ℕ) (y : V) := closedIndicator (G.dist (v i) y)
  let E (i : ℕ) (y : V) := evenIndicator (G.dist (v i) y)
  let I (a y : V) : ℕ := if a = y then 1 else 0
  have hp (y : V) : B 0 y + B 5 y + I (v 2) y + I (v 3) y ≤ E 2 y + E 3 y + I x y := by
    have h02 := profile_bounds hc v hg y 0 2 (by decide) (by decide)
    have h03 := profile_bounds hc v hg y 0 3 (by decide) (by decide)
    have h05 := profile_bounds hc v hg y 0 5 (by decide) (by decide)
    have h23 := profile_bounds hc v hg y 2 3 (by decide) (by decide)
    have h25 := profile_bounds hc v hg y 2 5 (by decide) (by decide)
    have h35 := profile_bounds hc v hg y 3 5 (by decide) (by decide)
    norm_num1 at h02 h03 h05 h23 h25 h35
    by_cases hy2 : v 2 = y
    · have hdist : G.dist (v 2) y = 0 := by rw [hy2]; simp
      have hne : v 3 ≠ y := by
        intro h
        have h' : G.dist (v 3) y = 0 := by rw [h]; simp
        omega
      dsimp only [B,E,I,closedIndicator,evenIndicator]
      split_ifs <;> omega
    by_cases hy3 : v 3 = y
    · have hdist : G.dist (v 3) y = 0 := by rw [hy3]; simp
      dsimp only [B,E,I,closedIndicator,evenIndicator]
      split_ifs <;> omega
    by_cases hyx : x = y
    · dsimp only [B,E,I,closedIndicator,evenIndicator]
      split_ifs <;> omega
    have hno : ¬((G.dist (v 0) y ≤ 1 ∨ G.dist (v 5) y ≤ 1) ∧
        G.dist (v 2) y = 3 ∧ G.dist (v 3) y = 3) := by
      rintro ⟨hn,h2,h3⟩
      exact hyx (bad y hn h2 h3).symm
    dsimp only [B,E,I,closedIndicator,evenIndicator]
    split_ifs <;> omega
  have ht := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun y _ => hp y)
  have hB (i : ℕ) : ∑ y : V, B i y = G.degree (v i) + 1 := dist_le_one_count hc (v i)
  have he (i : ℕ) : ∑ y : V, E i y ≤ G.secondSmallestDegree + 1 := sum_evenIndicator hb (v i)
  have hI (a : V) : ∑ y : V, I a y = 1 := by simp [I]
  simp only [Finset.sum_add_distrib,hB,hI] at ht
  have he2 := he 2
  have he3 := he 3
  have hs0 := hs 0 (by decide)
  have hs5 := hs 5 (by decide)
  omega
section FiveEndpoint
variable [Nontrivial V] [DecidableRel G.Adj] (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1) (v : ℕ → V)
    (hg : ∀ i j : ℕ, i ≤ j → j ≤ 5 → G.dist (v i) (v j) = j-i)
include hc hb hg in
lemma no_triangle_at_low_middle (hs : G.degree (v 2) < G.secondSmallestDegree) (z : V) :
    ¬(G.dist (v 1) z = 1 ∧ G.dist (v 2) z = 1 ∧ G.dist (v 3) z = 1) := by
  rintro ⟨h1,h2,h3⟩
  let w (i : ℕ) := if i = 2 then z else v i
  have hz (i : ℕ) (hi : i ≤ 5) (hi2 : i ≠ 2) :
      G.dist (v i) z = if i ≤ 2 then 2-i else i-2 := by
    have h01 := profile_bounds hc v hg z 0 1 (by decide) (by decide)
    have h03 := profile_bounds hc v hg z 0 3 (by decide) (by decide)
    have h14 := profile_bounds hc v hg z 1 4 (by decide) (by decide)
    have h34 := profile_bounds hc v hg z 3 4 (by decide) (by decide)
    have h15 := profile_bounds hc v hg z 1 5 (by decide) (by decide)
    have h35 := profile_bounds hc v hg z 3 5 (by decide) (by decide)
    norm_num1 at h01 h03 h14 h34 h15 h35
    interval_cases i <;> norm_num1 <;> simp only [if_true,if_false] <;> omega
  have hw (i j : ℕ) (hij : i ≤ j) (hj : j ≤ 5) : G.dist (w i) (w j) = j-i := by
    by_cases hi2 : i = 2
    · subst i
      by_cases hj2 : j = 2
      · subst j
        simp
      · have h := hz j hj hj2
        rw [SimpleGraph.dist_comm] at h
        simp only [w,if_pos rfl,if_neg hj2]
        rw [h,if_neg (by omega)]
    · by_cases hj2 : j = 2
      · subst j
        simpa only [w,if_pos rfl,if_neg hi2,if_pos hij] using hz i (by omega) hi2
      · simpa only [w,if_neg hi2,if_neg hj2] using hg i j hij hj
  obtain ⟨i,hi,hl⟩ := five_hits_low hc hb w hw
  have hne : v 2 ≠ w i := by
    by_cases hi2 : i = 2
    · subst i
      simp only [w,if_pos rfl]
      intro he
      rw [he,SimpleGraph.dist_self] at h2
      omega
    · have hi5 : i ≤ 5 := by simp at hi; omega
      simp only [w,if_neg hi2]
      intro he
      rcases lt_or_gt_of_ne hi2 with h | h
      · have hh := hg i 2 h.le (by decide)
        rw [he,SimpleGraph.dist_self] at hh
        omega
      · have hh := hg 2 i h.le hi5
        rw [he,SimpleGraph.dist_self] at hh
        omega
  have h := degree_pair (G := G) _ _ hne
  omega
private lemma right_cost (d0 d1 d2 d3 d4 d5 t : ℕ)
    (h01 : d0 ≤ d1+1 ∧ d1 ≤ d0+1) (h12 : d1 ≤ d2+1 ∧ d2 ≤ d1+1)
    (h23 : d2 ≤ d3+1 ∧ d3 ≤ d2+1) (h34 : d3 ≤ d4+1 ∧ d4 ≤ d3+1)
    (h45 : d4 ≤ d5+1 ∧ d5 ≤ d4+1) (h05 : 5 ≤ d0+d5)
    (ht : ¬(d1 = 1 ∧ d2 = 1 ∧ d3 = 1)) (h3 : 3 ≤ d3+t) (h5 : d5 ≤ t+1) :
    closedIndicator d0 + closedIndicator d1 + closedIndicator d3 + closedIndicator t ≤
      evenIndicator d2 + evenIndicator d3 + evenIndicator d4 + evenIndicator d5 := by
  unfold closedIndicator evenIndicator
  split_ifs <;> omega
include hc hg hb in
lemma bad_right_middle (hs2 : G.degree (v 2) < G.secondSmallestDegree)
    (hs : ∀ i ∈ ([0,1,3] : List ℕ), G.secondSmallestDegree ≤ G.degree (v i))
    (x : V) (hx5 : G.dist (v 5) x ≤ 1) (hx3 : G.dist (v 3) x = 3) :
    G.degree x < G.secondSmallestDegree := by
  classical
  let B (a y : V) := closedIndicator (G.dist a y)
  let E (i : ℕ) (y : V) := evenIndicator (G.dist (v i) y)
  have hp (y : V) : B (v 0) y + B (v 1) y + B (v 3) y + B x y ≤
      E 2 y + E 3 y + E 4 y + E 5 y := by
    have h01 := profile_bounds hc v hg y 0 1 (by decide) (by decide)
    have h12 := profile_bounds hc v hg y 1 2 (by decide) (by decide)
    have h23 := profile_bounds hc v hg y 2 3 (by decide) (by decide)
    have h34 := profile_bounds hc v hg y 3 4 (by decide) (by decide)
    have h45 := profile_bounds hc v hg y 4 5 (by decide) (by decide)
    have h05 := profile_bounds hc v hg y 0 5 (by decide) (by decide)
    norm_num1 at h01 h12 h23 h34 h45 h05
    have h3 := hc.dist_triangle (u := v 3) (v := y) (w := x)
    rw [SimpleGraph.dist_comm (u := y) (v := x)] at h3
    have h5 := hc.dist_triangle (u := v 5) (v := x) (w := y)
    exact right_cost _ _ _ _ _ _ _ ⟨h01.1,h01.2.1⟩ ⟨h12.1,h12.2.1⟩
      ⟨h23.1,h23.2.1⟩ ⟨h34.1,h34.2.1⟩ ⟨h45.1,h45.2.1⟩ h05.2.2
      (no_triangle_at_low_middle hc hb v hg hs2 y) (by omega) (by omega)
  have hstrict : B (v 0) (v 5) + B (v 1) (v 5) + B (v 3) (v 5) + B x (v 5) <
      E 2 (v 5) + E 3 (v 5) + E 4 (v 5) + E 5 (v 5) := by
    have h0 := hg 0 5 (by decide) (by decide)
    have h1 := hg 1 5 (by decide) (by decide)
    have h2 := hg 2 5 (by decide) (by decide)
    have h3 := hg 3 5 (by decide) (by decide)
    have h4 := hg 4 5 (by decide) (by decide)
    rw [SimpleGraph.dist_comm] at hx5
    norm_num [B,E,closedIndicator,evenIndicator,h0,h1,h2,h3,h4,hx5]
  have ht := Finset.sum_lt_sum (s := (Finset.univ : Finset V))
    (f := fun y => B (v 0) y + B (v 1) y + B (v 3) y + B x y)
    (g := fun y => E 2 y + E 3 y + E 4 y + E 5 y)
    (fun y _ => hp y) ⟨v 5,Finset.mem_univ _,hstrict⟩
  have hB (a : V) : ∑ y : V, B a y = G.degree a + 1 := dist_le_one_count hc a
  have he (i : ℕ) : ∑ y : V, E i y ≤ G.secondSmallestDegree + 1 := sum_evenIndicator hb (v i)
  simp only [Finset.sum_add_distrib,hB] at ht
  have he2 := he 2
  have he3 := he 3
  have he4 := he 4
  have he5 := he 5
  have hs0 := hs 0 (by decide)
  have hs1 := hs 1 (by decide)
  have hs3 := hs 3 (by decide)
  omega
include hc hg hb in
lemma middle_cannot_be_low (hs2 : G.degree (v 2) < G.secondSmallestDegree) : False := by
  have hs (i : ℕ) (hi : i ≤ 5) (hi2 : i ≠ 2) : G.secondSmallestDegree ≤ G.degree (v i) := by
    have hne : v 2 ≠ v i := by
      intro he
      rcases lt_or_gt_of_ne hi2 with h | h
      · have hh := hg i 2 h.le (by decide)
        rw [he,SimpleGraph.dist_self] at hh
        omega
      · have hh := hg 2 i h.le hi
        rw [he,SimpleGraph.dist_self] at hh
        omega
    exact (degree_pair _ _ hne).resolve_left (by omega)
  obtain ⟨x,hn,h2,h3⟩ := exists_bad hc v hg hb (hs 0 (by decide) (by decide)) (hs 5 (by decide) (by decide))
  have hx : G.degree x < G.secondSmallestDegree := by
    rcases hn with h | h
    · exact low_bad_left hc v hg hb (hs 3 (by decide) (by decide)) (hs 5 (by decide) (by decide)) x h h2 h3
    · refine bad_right_middle hc hb v hg hs2 ?_ x h h3
      intro i hi
      simp at hi
      exact hs i (by omega) (by omega)
  have hne : v 2 ≠ x := by
    intro he
    rw [he,SimpleGraph.dist_self] at h2
    omega
  have h := degree_pair (G := G) _ _ hne
  omega
include hc hg hb in
lemma geodesic_five_endpoints :
    G.degree (v 0) < G.secondSmallestDegree ∨ G.degree (v 5) < G.secondSmallestDegree := by
  obtain ⟨i,hi,hl⟩ := five_hits_low hc hb v hg
  simp at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact Or.inl hl
  · exact (middle_cannot_be_low hc hb v hg hl).elim
  · let w (i : ℕ) := v (5-i)
    have hw (i j : ℕ) (hi : i ≤ j) (hj : j ≤ 5) : G.dist (w i) (w j) = j-i := by
      dsimp only [w]
      rw [SimpleGraph.dist_comm, hg _ _ (by omega) (by omega)]
      omega
    exact (middle_cannot_be_low hc hb w hw hl).elim
  · exact Or.inr hl
end FiveEndpoint
lemma five_endpoints [Nontrivial V] [DecidableRel G.Adj] (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1) (a b : V) (hd : G.dist a b = 5) :
    G.degree a < G.secondSmallestDegree ∨ G.degree b < G.secondSmallestDegree := by
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist a b
  have hg (i j : ℕ) (hi : i ≤ j) (hj : j ≤ 5) :
      G.dist (p.getVert i) (p.getVert j) = j-i := geodesic hc p hp _ _ hi (by omega)
  have h := geodesic_five_endpoints hc hb p.getVert hg
  rw [p.getVert_zero,p.getVert_of_length_le (by omega : p.length ≤ 5)] at h
  exact h
lemma diameter_le_five [Nontrivial V] [DecidableRel G.Adj] (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree) : G.diam ≤ 5 := by
  have hb' : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1 := by
    simpa only [Nat.add_comm 1] using hb
  by_contra! h
  obtain ⟨a,b,hab⟩ := G.exists_dist_eq_diam
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist a b
  let v := p.getVert
  have hg (i j : ℕ) (hi : i ≤ j) (hj : j ≤ 6) :
      G.dist (v i) (v j) = j-i := geodesic hc p hp _ _ hi (by omega)
  have vne (i j : ℕ) (hi : i < j) (hj : j ≤ 6) : v i ≠ v j := by
    intro he
    have h := hg i j hi.le hj
    rw [he,SimpleGraph.dist_self] at h
    omega
  have h05 := five_endpoints hc hb' _ _ (hg 0 5 (by decide) (by decide))
  have h16 := five_endpoints hc hb' _ _ (hg 1 6 (by decide) (by decide))
  have h01 := degree_pair (G := G) _ _ (vne 0 1 (by decide) (by decide))
  have h06 := degree_pair (G := G) _ _ (vne 0 6 (by decide) (by decide))
  have h15 := degree_pair (G := G) _ _ (vne 1 5 (by decide) (by decide))
  have h56 := degree_pair (G := G) _ _ (vne 5 6 (by decide) (by decide))
  omega
end OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
end
-- Source module Graph189MinimumCutOrder
section
namespace Graph189CutSides
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem connected_after_smaller_deletion (T : Finset V) (ht : T.card < G.vertexConnectivity) :
    (G.induce {u : V | u ∉ T}).Connected := by
  classical
  by_contra bad
  have hn := Fintype.one_lt_card (α := V)
  have bound : G.vertexConnectivity ≤ T.card := by
    unfold vertexConnectivity
    rw [if_neg (by omega : ¬ Fintype.card V ≤ 1)]
    exact Nat.sInf_le ⟨T,rfl,Or.inl bad⟩
  omega
end Graph189CutSides
end
-- Source module Graph189DistanceLayers
section
namespace Graph189LowDegreeTwo
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem two_edges {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hne : a ≠ c) (hn : ¬ G.Adj a c) : G.dist a c = 2 := by
  let p : G.Walk a c := .cons hab (.cons hbc .nil)
  have hp : G.dist a c ≤ 2 := by simpa [p] using G.dist_le p
  have hpos : 0 < G.dist a c := Nat.pos_of_ne_zero
    (fun h => hne (p.reachable.dist_eq_zero_iff.mp h))
  have hone : G.dist a c ≠ 1 := fun h => hn (dist_eq_one_iff_adj.mp h)
  omega
end Graph189LowDegreeTwo
end
-- Source module Graph189ExteriorPopulation
section
namespace Graph189ExteriorDegreeCycle
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
theorem degree_induce_filter {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (S : Set V) [Fintype S] [DecidablePred (· ∈ S)] (x : S) :
    (G.induce S).degree x = ((G.neighborFinset x.val).filter (fun v => v ∈ S)).card := by
  classical
  let f : S ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have same : ((G.induce S).neighborFinset x).map f =
      (G.neighborFinset x.val).filter (fun y => y ∈ S) := by
    ext y
    constructor
    · intro hy
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hy
      exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr
        (((G.induce S).mem_neighborFinset _ _).mp hu),u.property⟩
    · intro hy
      obtain ⟨he,hs⟩ := mem_filter.mp hy
      exact mem_map.mpr ⟨⟨y,hs⟩,((G.induce S).mem_neighborFinset _ _).mpr
        ((G.mem_neighborFinset _ _).mp he),rfl⟩
  have card := congrArg Finset.card same
  rwa [card_map,(G.induce S).card_neighborFinset_eq_degree] at card
end Graph189ExteriorDegreeCycle
end
-- Source module Graph189PortLabels
section
namespace Graph189PortLabels
open Finset
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def support (S : Finset V) (v : V) := S.filter (G.Adj v)
end Graph189PortLabels
end
-- Source module Graph189PortDifference
section
namespace Graph189PortDifference
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {A B S : Finset V}
omit [DecidableRel G.Adj] in
theorem even_cover (R Y : Finset V) (k : ℕ) (dis : Disjoint R Y)
    (cap : ∀ a, G.distEven a ≤ k+1)
    (cover : ∀ v ∈ Y, ∃ a ∈ R, Even (G.dist a v)) : Y.card ≤ R.card*k := by
  classical
  let E (a : V) := (univ.filter (fun y => Even (G.dist a y))).erase a
  have count (a : V) : (E a).card ≤ k := by
    have self : a ∈ univ.filter (fun y => Even (G.dist a y)) := by simp
    have c := card_erase_of_mem self
    have ca := cap a
    change (univ.filter (fun y => Even (G.dist a y))).card ≤ k+1 at ca
    dsimp [E]; omega
  have incl : Y ⊆ R.biUnion E := by
    intro y hy
    obtain ⟨a,ha,he⟩ := cover y hy
    exact mem_biUnion.mpr ⟨a,ha,mem_erase.mpr
      ⟨fun eq => (Finset.disjoint_left.mp dis ha) (eq ▸ hy),mem_filter.mpr ⟨mem_univ _,he⟩⟩⟩
  calc Y.card ≤ (R.biUnion E).card := card_le_card incl
       _ ≤ ∑ a ∈ R, (E a).card := card_biUnion_le
       _ ≤ ∑ _a ∈ R, k := Finset.sum_le_sum (fun a _ => count a)
       _ = _ := by simp
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem cross_two (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    {x v j : V} (hx : x ∈ A) (hv : v ∈ B) (xj : G.Adj x j) (jv : G.Adj j v) :
    G.dist x v = 2 := by
  have ne : x ≠ v := by rintro rfl; exact Finset.disjoint_left.mp sides.apart hx hv
  have lo := (hc x v).one_lt_dist_of_ne_of_not_adj ne (sides.no_cross x hx v hv)
  have hi := hc.dist_triangle (u:=x) (v:=j) (w:=v)
  rw [dist_eq_one_iff_adj.mpr xj,dist_eq_one_iff_adj.mpr jv] at hi
  omega
end Graph189PortDifference
end
-- Source module Graph189TwofoldCover
section
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189TwofoldCover
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {A B S Y : Finset V}
omit [Fintype V] in
theorem odd_noncontact (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    {x y : V} (hx : x ∈ A) (hy : y ∈ B) (bound : G.dist x y ≤ 4)
    (odd : ¬ Even (G.dist x y)) (nonport : ∀ j ∈ S, ¬ G.Adj j y) :
    ∃ j ∈ S, G.Adj x j ∧ G.dist j y = 2 := by
  have nx : G.dist x y ≠ 1 := fun eq => sides.no_cross x hx y hy (dist_eq_one_iff_adj.mp eq)
  have d3 : G.dist x y = 3 := by rw [Nat.even_iff] at odd; omega
  obtain ⟨p,hp⟩ := (hc x y).exists_walk_length_eq_dist
  obtain ⟨j,hj,hm⟩ := sides.meets hx hy p
  have lengths := congrArg SimpleGraph.Walk.length (Walk.take_spec p hm)
  rw [SimpleGraph.Walk.length_append] at lengths
  have left := G.dist_le (p.takeUntil j hm)
  have right := G.dist_le (p.dropUntil j hm)
  have tri := hc.dist_triangle (u:=x) (v:=j) (w:=y)
  have xj : G.dist x j ≠ 0 := fun eq =>
    Finset.disjoint_left.mp sides.left_cut hx ((hc.dist_eq_zero_iff.mp eq).symm ▸ hj)
  have jy : G.dist j y ≠ 0 := fun eq =>
    Finset.disjoint_left.mp sides.right_cut hy ((hc.dist_eq_zero_iff.mp eq) ▸ hj)
  have jy' : G.dist j y ≠ 1 := fun eq => nonport j hj (dist_eq_one_iff_adj.mp eq)
  exact ⟨j,hj,dist_eq_one_iff_adj.mp (by omega),by omega⟩
theorem outside_quota {k : ℕ} (cap : ∀ u, G.distEven u ≤ k+1)
    (Y : Finset V) {u : V} (outside : u ∉ Y) :
    (Y.filter (fun y => Even (G.dist u y))).card ≤ k := by
  classical
  let E := univ.filter (fun y => Even (G.dist u y))
  have su : u ∈ E := by simp [E]
  have incl : Y.filter (fun y => Even (G.dist u y)) ⊆ E.erase u := by
    intro y hy
    obtain ⟨ym,ye⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨fun eq => outside (eq ▸ ym),mem_filter.mpr ⟨mem_univ _,ye⟩⟩
  have h := card_le_card incl
  have he := card_erase_add_one su
  have hcap : E.card ≤ k+1 := cap u
  omega
variable [Nontrivial V] [DecidableRel G.Adj]
omit [Fintype V] [DecidableEq V] [Nontrivial V] in
theorem private_predecessor (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    {i y : V} (hy : y ∈ B) (hi : i ∈ S) (two : G.dist i y = 2)
    (nonport : ∀ j ∈ S, ¬G.Adj j y)
    (unique : ∀ j ∈ S, G.dist j y = 2 → i = j) :
    ∃ v ∈ B, S.filter (G.Adj v) = {i} := by
  classical
  have ed : G.edist i y = 2 := by rw [←(hc i y).coe_dist_eq_edist,two]; rfl
  obtain ⟨v,hv⟩ := (edist_eq_two_iff.mp ed).2.2
  obtain ⟨iv,yv⟩ := G.mem_commonNeighbors.mp hv
  have vb : v ∈ B := by
    rcases sides.cover v with va | vb | vs
    · exact (sides.no_cross v va y hy yv.symm).elim
    · exact vb
    · exact (nonport v vs yv.symm).elim
  refine ⟨v,vb,?_⟩
  ext j
  constructor
  · intro h
    obtain ⟨js,vj⟩ := mem_filter.mp h
    have ne : j ≠ y := fun eq => Finset.disjoint_left.mp sides.right_cut hy (eq ▸ js)
    have lo := (hc j y).one_lt_dist_of_ne_of_not_adj ne (nonport j js)
    have up := hc.dist_triangle (u:=j) (v:=v) (w:=y)
    rw [dist_eq_one_iff_adj.mpr vj.symm,dist_eq_one_iff_adj.mpr yv.symm] at up
    exact mem_singleton.mpr (unique j js (by omega)).symm
  · rintro h
    obtain rfl := mem_singleton.mp h
    exact mem_filter.mpr ⟨hi,iv.symm⟩
end Graph189TwofoldCover
end
-- Source module Graph189PrivateRepresentativeBound
section
open Finset SimpleGraph
namespace Graph189PrivateRepresentativeBound
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S : Finset V} {p q : V}
theorem cross_dist (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (pair : S={p,q}) {x y : V} (xa : x∈A) (yb : y∈B) :
    G.dist x y=min (G.dist x p+G.dist p y) (G.dist x q+G.dist q y) := by
  apply le_antisymm (le_min (hc.dist_triangle (v:=p)) (hc.dist_triangle (v:=q)))
  obtain ⟨w,len⟩ := (hc x y).exists_walk_length_eq_dist
  obtain ⟨i,si,hit⟩ := sides.meets xa yb w
  have sum := congrArg Walk.length (Walk.take_spec w hit)
  rw [Walk.length_append,len] at sum
  have lower := G.dist_le (w.takeUntil i hit)
  have upper := G.dist_le (w.dropUntil i hit)
  have cost : G.dist x i+G.dist i y ≤ G.dist x y := by omega
  rcases (show i=p ∨ i=q by simpa only [pair,mem_insert,mem_singleton] using si) with rfl|rfl
  · exact (min_le_left _ _).trans cost
  · exact (min_le_right _ _).trans cost
private theorem weights (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    1+(if a=1 ∧ b=1 then 1 else 0) ≤
      (if Even (min (1+a) (2+b)) then 1 else 0)+
      (if Even (min (2+a) (1+b)) then 1 else 0)+
      (if a=2 ∧ b=2 then 1 else 0)+(if 3 ≤ a ∧ 3 ≤ b then 1 else 0) := by
  simp only [Nat.even_iff]
  split_ifs <;> omega
private theorem quota (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1)
    (sides : Graph189CutSides.CutSides G A B S) {x c : V}
    (xa : x∈A) (cs : c∈S) (ed : G.dist x c=2) :
    (B.filter (fun y => Even (G.dist x y))).card+1 ≤ G.secondSmallestDegree := by
  classical
  let T := B.filter (fun y => Even (G.dist x y))
  have no : c∉T := fun h => Finset.disjoint_left.mp sides.right_cut (mem_filter.mp h).1 cs
  have self : x∉insert c T := by
    intro h
    rcases mem_insert.mp h with rfl|hx
    · exact Finset.disjoint_left.mp sides.left_cut xa cs
    · exact Finset.disjoint_left.mp sides.apart xa (mem_filter.mp hx).1
  have bound := Graph189TwofoldCover.outside_quota cap (insert c T) self
  rw [filter_eq_self.mpr (by
    intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · simp [ed]
    · exact (mem_filter.mp hw).2),card_insert_of_notMem no] at bound
  exact bound
theorem order (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (pair : S={p,q}) (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1)
    {u v : V} (ua : u∈A) (up : G.dist u p=1) (uq : G.dist u q=2)
    (va : v∈A) (vp : G.dist v p=2) (vq : G.dist v q=1) :
    B.card+(B.filter (fun y => G.dist p y=1 ∧ G.dist q y=1)).card+2 ≤
      2*G.secondSmallestDegree+(B.filter (fun y => G.dist p y=2 ∧ G.dist q y=2)).card+
      (B.filter (fun y => 3 ≤ G.dist p y ∧ 3 ≤ G.dist q y)).card := by
  classical
  have ps : p∈S := by simp [pair]
  have qs : q∈S := by simp [pair]
  have pos (i : V) (si : i∈S) (y : V) (yb : y∈B) : 1 ≤ G.dist i y := by
    have diff : G.dist i y≠0 := fun eq => Finset.disjoint_left.mp sides.right_cut yb
      ((hc.dist_eq_zero_iff.mp eq) ▸ si)
    omega
  have unit (y : V) (yb : y∈B) := weights (G.dist p y) (G.dist q y) (pos p ps y yb) (pos q qs y yb)
  have atY (y : V) (yb : y∈B) :
      1+(if G.dist p y=1 ∧ G.dist q y=1 then 1 else 0) ≤
        (if Even (G.dist u y) then 1 else 0)+(if Even (G.dist v y) then 1 else 0)+
        (if G.dist p y=2 ∧ G.dist q y=2 then 1 else 0)+(if 3 ≤ G.dist p y ∧ 3 ≤ G.dist q y then 1 else 0) := by
    rw [cross_dist hc sides pair ua yb,cross_dist hc sides pair va yb,up,uq,vp,vq]
    exact unit y yb
  have total := Finset.sum_le_sum atY
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_boole,smul_eq_mul,mul_one,Nat.cast_id] at total
  have U := quota cap sides ua qs uq
  have W := quota cap sides va ps vp
  omega
end Graph189PrivateRepresentativeBound
end
-- Source module Graph189EdgeOrder
section
namespace Graph189EdgeOrder
open Finset SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem predecessor {x z : V} {j : ℕ} (hz : G.dist x z = j+1) :
    ∃ a, G.dist x a = j ∧ G.Adj a z := by
  have hr : G.dist z x = j+1 := by rwa [dist_comm]
  have hp : G.Reachable z x := Reachable.of_dist_ne_zero (by omega)
  obtain ⟨walk,hlen⟩ := hp.exists_walk_length_eq_dist
  cases walk with
  | nil => simp at hz
  | cons he tail =>
    rename_i a
    have ht : tail.length = j := by rw [Walk.length_cons,hr] at hlen; omega
    have hh : G.dist x a ≤ j := by rw [dist_comm]; exact ht ▸ G.dist_le tail
    have := he.diff_dist_adj (u := x)
    exact ⟨a,by omega,he.symm⟩
theorem edge_order (hc : G.Connected) {x y : V} (hxy : G.Adj x y) {k : ℕ}
    (cap : ∀ v, G.distEven v ≤ k+1) :
    Fintype.card V ≤ 2*k+2+(G.neighborFinset x ∩ G.neighborFinset y).card +
      k*(k+1+(G.neighborFinset x ∩ G.neighborFinset y).card-G.degree y) := by
  classical
  let E (v : V) := Finset.univ.filter (fun w => Even (G.dist v w))
  let X := G.neighborFinset x
  let Y := G.neighborFinset y
  let C := X ∩ Y
  let A := E x \ Y
  let T := univ.filter (fun w => 3 ≤ G.dist x w ∧ 3 ≤ G.dist y w ∧ ¬Even (G.dist x w))
  have ecap (v : V) : (E v).card ≤ k+1 := cap v
  have yw (w : V) (hw : w ∈ Y) : G.Adj y w := (G.mem_neighborFinset _ _).mp hw
  have yn (w : V) (hw : w ∈ Y \ X) : w ∈ E x := by
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hw
    have htwo := hc.dist_triangle (u := x) (v := y) (w := w)
    rw [dist_eq_one_iff_adj.mpr hxy,dist_eq_one_iff_adj.mpr (yw _ hy)] at htwo
    have notone : G.dist x w ≠ 1 := fun h => hn ((G.mem_neighborFinset _ _).mpr (dist_eq_one_iff_adj.mp h))
    exact mem_filter.mpr ⟨mem_univ _,by rw [Nat.even_iff]; omega⟩
  have asub : A ∪ (Y \ X) ⊆ E x := by
    intro w hw
    exact (mem_union.mp hw).elim (fun ha => (mem_sdiff.mp ha).1) (yn w)
  have dj : Disjoint A (Y \ X) := by
    rw [Finset.disjoint_left]
    exact fun _ ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
  have ac : A.card ≤ k+1+C.card-G.degree y := by
    have hh := (card_le_card asub).trans (ecap x)
    rw [card_union_of_disjoint dj] at hh
    have hs := Finset.card_sdiff_add_card_inter Y X
    rw [Finset.inter_comm Y X] at hs
    have hy : Y.card = G.degree y := G.card_neighborFinset_eq_degree y
    change A.card ≤ k+1+(X ∩ Y).card-G.degree y
    omega
  let row (a : V) := T.filter (fun w => G.Adj a w ∧ G.dist x w = G.dist x a+1)
  have rcap (a : V) : (row a).card ≤ k := by
    by_cases hn : (row a).Nonempty
    · obtain ⟨w,hw⟩ := hn
      obtain ⟨ht,_,he⟩ := mem_filter.mp hw
      have hh := (mem_filter.mp ht).2.1
      obtain ⟨b,hb,hab⟩ := predecessor (G := G) (x := x) (z := a) (j := G.dist x a-1) (by omega)
      have hs : insert b (row a) ⊆ E b := by
        intro v hv
        rcases mem_insert.mp hv with rfl | hv
        · exact mem_filter.mpr ⟨mem_univ _,by simp⟩
        · obtain ⟨_,hav,hvlen⟩ := mem_filter.mp hv
          have hlu := hc.dist_triangle (u := b) (v := a) (w := v)
          rw [dist_eq_one_iff_adj.mpr hab,dist_eq_one_iff_adj.mpr hav] at hlu
          have hlo := hc.dist_triangle (u := x) (v := b) (w := v)
          exact mem_filter.mpr ⟨mem_univ _,by rw [Nat.even_iff]; omega⟩
      have hnb : b ∉ row a := by intro h; have := (mem_filter.mp h).2.2; omega
      have hsize := (card_le_card hs).trans (ecap b)
      rw [Finset.card_insert_of_notMem hnb] at hsize
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  have tr : T ⊆ A.biUnion row := by
    intro w hw
    obtain ⟨hx,hy,ho⟩ := (mem_filter.mp hw).2
    obtain ⟨a,ha,haw⟩ := predecessor (G := G) (x := x) (z := w) (j := G.dist x w-1) (by omega)
    have he : Even (G.dist x a) := by rw [Nat.even_iff] at ho ⊢; omega
    have hna : a ∉ Y := by
      intro h
      have ht := hc.dist_triangle (u := y) (v := a) (w := w)
      rw [dist_eq_one_iff_adj.mpr (yw _ h),dist_eq_one_iff_adj.mpr haw] at ht
      omega
    exact mem_biUnion.mpr ⟨a,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,he⟩,hna⟩,
      mem_filter.mpr ⟨hw,haw,by omega⟩⟩
  have tc : T.card ≤ k*A.card := calc
    T.card ≤ (A.biUnion row).card := card_le_card tr
    _ ≤ ∑ a ∈ A, (row a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ A, k := Finset.sum_le_sum fun a _ => rcap a
    _ = _ := by simp [Nat.mul_comm]
  have all : univ ⊆ ((E x ∪ E y) ∪ C) ∪ T := by
    intro v _
    by_cases ex : Even (G.dist x v)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,ex⟩)))
    by_cases ey : Even (G.dist y v)
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,ey⟩)))
    have h1 := hc.dist_triangle (u:=x) (v:=y) (w:=v)
    have h2 := hc.dist_triangle (u:=y) (v:=x) (w:=v)
    rw [dist_eq_one_iff_adj.mpr hxy] at h1
    rw [dist_eq_one_iff_adj.mpr hxy.symm] at h2
    have o1 := ex
    have o2 := ey
    rw [Nat.even_iff] at o1 o2
    by_cases large : 3 ≤ G.dist x v
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,large,by omega,ex⟩)
    · have ax : G.dist x v = 1 := by omega
      have ay : G.dist y v = 1 := by omega
      exact mem_union_left _ (mem_union_right _ (mem_inter.mpr
        ⟨(G.mem_neighborFinset _ _).mpr (dist_eq_one_iff_adj.mp ax),
         (G.mem_neighborFinset _ _).mpr (dist_eq_one_iff_adj.mp ay)⟩))
  have total := card_le_card all
  rw [card_univ] at total
  have h1 := Finset.card_union_le (E x) (E y)
  have h2 := Finset.card_union_le (E x ∪ E y) C
  have h3 := Finset.card_union_le ((E x ∪ E y) ∪ C) T
  have mul := Nat.mul_le_mul_left k ac
  have ecx := ecap x
  have ecy := ecap y
  change Fintype.card V ≤ 2*k+2+C.card+k*(k+1+C.card-G.degree y)
  omega
end Graph189EdgeOrder
end
-- Source module Graph189CleanSideCounts
section
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189CleanSideCounts
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S : Finset V} {p q : V}
structure Clean (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (p q : V) : Prop where
  private_ports : ∀x∈A, ¬(G.Adj x p ∧ G.Adj x q)
  at_two : ∀x∈A, G.secondSmallestDegree ≤ G.degree x → G.dist p x=2 ∨ G.dist q x=2
  nonport : ∀x∈A, G.secondSmallestDegree ≤ G.degree x → G.dist p x≠1 → G.dist q x≠1 →
    G.dist p x=2 ∧ G.dist q x=2
omit [Nontrivial V] in
private theorem shell (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1)
    (sides : Graph189CutSides.CutSides G A B S) {i : V} (is_ : i∈S) :
    (A.filter (fun x => G.dist i x=2)).card+(B.filter (fun x => G.dist i x=2)).card ≤ G.secondSmallestDegree := by
  classical
  have dis := sides.apart.mono (filter_subset (fun x => G.dist i x=2) A)
    (filter_subset (fun x => G.dist i x=2) B)
  rw [←card_union_of_disjoint dis,←filter_union]
  have quota := Graph189TwofoldCover.outside_quota cap (A∪B) (u:=i) (fun h =>
    (mem_union.mp h).elim (fun a => Finset.disjoint_left.mp sides.left_cut a is_)
      (fun b => Finset.disjoint_left.mp sides.right_cut b is_))
  apply le_trans (card_le_card ?_) quota
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,by rw [(mem_filter.mp hx).2]; decide⟩
private theorem other_weight (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (if a≠1 ∧ b≠1 then 1 else 0)+(if a=2 ∧ b=2 then 1 else 0) ≤
      (if a=2 then 1 else 0)+(if b=2 then 1 else 0)+(if 3 ≤ a ∧ 3 ≤ b then 1 else 0) := by
  split_ifs <;> omega
theorem anchors (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (pair : S={p,q}) (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1) (clean : Clean G A p q) :
    (A.filter (fun x => G.secondSmallestDegree ≤ G.degree x)).card+
    (A.filter (fun x => G.secondSmallestDegree ≤ G.degree x ∧ G.dist p x≠1 ∧ G.dist q x≠1)).card+
    (B.filter (fun x => G.dist p x≠1 ∧ G.dist q x≠1)).card+
    (B.filter (fun x => G.dist p x=2 ∧ G.dist q x=2)).card ≤
    2*G.secondSmallestDegree+(B.filter (fun x => 3 ≤ G.dist p x ∧ 3 ≤ G.dist q x)).card := by
  classical
  have ps : p∈S := by simp [pair]
  have qs : q∈S := by simp [pair]
  have left (x : V) (ax : x∈A) :
      (if G.secondSmallestDegree ≤ G.degree x then 1 else 0)+
      (if G.secondSmallestDegree ≤ G.degree x ∧ G.dist p x≠1 ∧ G.dist q x≠1 then 1 else 0) ≤
      (if G.dist p x=2 then 1 else 0)+(if G.dist q x=2 then 1 else 0) := by
    by_cases high : G.secondSmallestDegree ≤ G.degree x
    · have atTwo := clean.at_two x ax high
      have both := clean.nonport x ax high
      split_ifs <;> omega
    · simp [high]
  have pos (i : V) (si : i∈S) (y : V) (yb : y∈B) : 1 ≤ G.dist i y := by
    have ne : G.dist i y≠0 := fun eq => Finset.disjoint_left.mp sides.right_cut yb
      ((hc.dist_eq_zero_iff.mp eq) ▸ si)
    omega
  have right (x : V) (bx : x∈B) := other_weight _ _ (pos p ps x bx) (pos q qs x bx)
  have X := Finset.sum_le_sum left
  have Y := Finset.sum_le_sum right
  simp only [Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id] at X Y
  have P := shell cap sides ps
  have Q := shell cap sides qs
  omega
theorem edge_triangle (hc : G.Connected) (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1)
    (big : 3*G.secondSmallestDegree+2 < Fintype.card V) {x y : V} (xy : G.Adj x y) :
    ∃z,G.Adj x z ∧ G.Adj y z := by
  classical
  by_contra absent
  have empty {a b : V} (no : ¬∃z,G.Adj a z ∧ G.Adj b z) :
      G.neighborFinset a∩G.neighborFinset b=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z mem
    exact no ⟨z,(G.mem_neighborFinset _ _).mp (mem_inter.mp mem).1,
      (G.mem_neighborFinset _ _).mp (mem_inter.mp mem).2⟩
  have deny {a b : V} (edge : G.Adj a b) (high : G.secondSmallestDegree ≤ G.degree b)
      (no : ¬∃z,G.Adj a z ∧ G.Adj b z) : False := by
    have order := Graph189EdgeOrder.edge_order hc edge cap
    rw [empty no,card_empty] at order
    simp only [Nat.add_zero] at order
    have product := Nat.mul_le_mul_left G.secondSmallestDegree
      (show G.secondSmallestDegree+1-G.degree b≤1 by omega)
    omega
  rcases degree_pair (G:=G) x y xy.ne with h|h
  · exact deny xy.symm h (fun ⟨z,yz,xz⟩ => absent ⟨z,xz,yz⟩)
  · exact deny xy h absent
theorem representatives (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (pair : S={p,q}) (ne : p≠q) (sc : S.card ≤ G.vertexConnectivity)
    (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1) (big : 3*G.secondSmallestDegree+2 < Fintype.card V)
    (clean : Clean G A p q) :
    (∃ u∈A, G.dist u p=1 ∧ G.dist u q=2) ∧ (∃ v∈A,G.dist v p=2 ∧ G.dist v q=1) := by
  classical
  have ps : p∈S := by simp [pair]
  have qs : q∈S := by simp [pair]
  have contact (i : V) (si : i∈S) : ∃ u∈A, G.secondSmallestDegree ≤ G.degree u ∧ G.Adj u i := by
    obtain ⟨⟨x,xa,xi⟩,_⟩ := sides.contacts_of_minimum (fun T h =>
      Graph189CutSides.connected_after_smaller_deletion (G:=G) T (h.trans_le sc)) si
    obtain ⟨z,xz,iz⟩ := edge_triangle hc cap big xi
    have za : z∈A := by
      rcases sides.cover z with za|zb|zs
      · exact za
      · exact False.elim (sides.no_cross _ xa _ zb xz)
      · have zi : z≠i := iz.ne.symm
        have one : i=p ∨ i=q := by simpa [pair] using si
        have two : z=p ∨ z=q := by simpa [pair] using zs
        rcases one with ip|iq <;> rcases two with zp|zq
        · exact False.elim (zi (zp.trans ip.symm))
        · exact False.elim (clean.private_ports _ xa ⟨ip ▸ xi,zq ▸ xz⟩)
        · exact False.elim (clean.private_ports _ xa ⟨zp ▸ xz,iq ▸ xi⟩)
        · exact False.elim (zi (zq.trans iq.symm))
    rcases degree_pair (G:=G) x z xz.ne with h|h
    · exact ⟨x,xa,h,xi⟩
    · exact ⟨z,za,h,iz.symm⟩
  obtain ⟨u,ua,uh,up⟩ := contact p ps
  obtain ⟨v,va,vh,vq⟩ := contact q qs
  have U := clean.at_two u ua uh
  have W := clean.at_two v va vh
  rw [dist_eq_one_iff_adj.mpr up.symm] at U
  rw [dist_eq_one_iff_adj.mpr vq.symm] at W
  exact ⟨⟨u,ua,dist_eq_one_iff_adj.mpr up,(G.dist_comm (u:=u) (v:=q)).trans (U.resolve_left (by decide))⟩,
    ⟨v,va,(G.dist_comm (u:=v) (v:=p)).trans (W.resolve_right (by decide)),dist_eq_one_iff_adj.mpr vq⟩⟩
end Graph189CleanSideCounts
end
-- Source module Graph189CleanSideRoute
section
open SimpleGraph Finset Graph189DenseSideRoute
namespace Graph189CleanSideRoute
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem loss {A B S : Finset V} (sides : Graph189CutSides.CutSides G A B S) {p q : V}
    (pair : S={p,q}) (free : ∀x∈A,¬(G.Adj x p ∧ G.Adj x q))
    (x : A) : G.degree x.val≤(G.induce (A:Set V)).degree x+1 := by
  classical
  let N := G.neighborFinset x.val
  let T := S.filter (G.Adj x.val)
  have one : T.card≤1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨us,xu⟩ := mem_filter.mp hu
    obtain ⟨vs,xv⟩ := mem_filter.mp hv
    have cases (w : V) (ws : w∈S) : w=p ∨ w=q := by simpa [pair] using ws
    rcases cases u us with rfl|rfl <;> rcases cases v vs with rfl|rfl
    · rfl
    · exact (free _ x.property ⟨xu,xv⟩).elim
    · exact (free _ x.property ⟨xv,xu⟩).elim
    · rfl
  have sub : N⊆N.filter (fun v => v∈(A:Set V))∪T := by
    intro v hv
    have e := (G.mem_neighborFinset _ _).mp hv
    rcases sides.cover v with va|vb|vs
    · exact mem_union_left _ (mem_filter.mpr ⟨hv,va⟩)
    · exact (sides.no_cross _ x.property _ vb e).elim
    · exact mem_union_right _ (mem_filter.mpr ⟨vs,e⟩)
  have count := (card_le_card sub).trans (card_union_le _ _)
  rw [Graph189ExteriorDegreeCycle.degree_induce_filter]
  rw [←G.card_neighborFinset_eq_degree]
  exact count.trans (Nat.add_le_add_left one _)
end Graph189CleanSideRoute
end
-- Source module Graph189DirtyRoutes
section
open Finset SimpleGraph Graph189DenseSideRoute
namespace Graph189DirtyRoutes
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {p q : V}
theorem contacts (hc : G.Connected) (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1)
    (sides : Graph189CutSides.CutSides G A B S) (pair : S={p,q})
    (sc : S.card ≤ G.vertexConnectivity) (big : 3*G.secondSmallestDegree+2 < Fintype.card V)
    (free : ∀x∈A,¬(G.Adj x p ∧ G.Adj x q)) : 2≤(A.filter (G.Adj p)).card := by
  classical
  have ps : p∈S := by simp [pair]
  obtain ⟨⟨x,xa,xp⟩,_⟩ := sides.contacts_of_minimum (fun T h =>
    Graph189CutSides.connected_after_smaller_deletion (G:=G) T (h.trans_le sc)) ps
  obtain ⟨v,xv,pv⟩ := Graph189CleanSideCounts.edge_triangle hc cap big xp
  have va : v∈A := by
    rcases sides.cover v with mem|vb|vs
    · exact mem
    · exact (sides.no_cross x xa v vb xv).elim
    · rcases (show v=p ∨ v=q by simpa [pair] using vs) with e|e
      · exact (pv.ne e.symm).elim
      · exact (free x xa ⟨xp,e ▸ xv⟩).elim
  exact one_lt_card.mpr ⟨x,mem_filter.mpr ⟨xa,xp.symm⟩,v,mem_filter.mpr ⟨va,pv⟩,xv.ne⟩
end Graph189DirtyRoutes
end
-- Source module Graph189BoundaryDebit
section
open Finset SimpleGraph
namespace Graph189BoundaryDebit
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S Y : Finset V}
theorem even_quota (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {u : V | u ∉ T}).Connected)
    {k : ℕ} (cap : ∀ v, G.distEven v ≤ k+1) (sub : Y ⊆ B) {x : V} (hx : x ∈ A) :
    (Y.filter (fun v => Even (G.dist x v))).card + S.card ≤
      k + (Graph189PortLabels.support G S x).card := by
  classical
  let P := Graph189PortLabels.support G S x
  let regions := (univ.filter (fun y => Even (G.dist x y))).erase x
  let E := regions \ B
  let K := P ∪ E
  let W := A.filter (fun y => y = x ∨ G.Adj x y)
  have xw : x ∈ W := mem_filter.mpr ⟨hx,Or.inl rfl⟩
  have xk : x ∉ K := by
    intro h
    rcases mem_union.mp h with p | e
    · exact Finset.disjoint_left.mp sides.left_cut hx (mem_filter.mp p).1
    · exact (mem_erase.mp (mem_sdiff.mp e).1).1 rfl
  have b_free {b : V} (hb : b ∈ B) : b ∉ K := by
    intro h
    rcases mem_union.mp h with p | e
    · exact Finset.disjoint_left.mp sides.right_cut hb (mem_filter.mp p).1
    · exact (mem_sdiff.mp e).2 hb
  have exit {a b : V} (ha : a ∈ W) (hb : b ∉ W) (ab : G.Adj a b) : b ∈ K := by
    obtain ⟨aa,ax⟩ := mem_filter.mp ha
    have nb : b ∉ B := fun h => sides.no_cross a aa b h ab
    by_cases xb : G.Adj x b
    · rcases sides.cover b with ba | bb | bs
      · exact (hb (mem_filter.mpr ⟨ba,Or.inr xb⟩)).elim
      · exact (nb bb).elim
      · exact mem_union_left _ (mem_filter.mpr ⟨bs,xb⟩)
    · have ne : x ≠ b := fun eq => hb (eq ▸ xw)
      have xa : G.Adj x a := ax.resolve_left (fun e => xb (e ▸ ab))
      have two := hc.dist_triangle (u:=x) (v:=a) (w:=b)
      rw [dist_eq_one_iff_adj.mpr xa,dist_eq_one_iff_adj.mpr ab] at two
      have nz : G.dist x b ≠ 0 := fun eq => ne (hc.dist_eq_zero_iff.mp eq)
      have no : G.dist x b ≠ 1 := fun eq => xb (dist_eq_one_iff_adj.mp eq)
      have dist : G.dist x b = 2 := by omega
      have even : Even (G.dist x b) := by rw [dist]; decide
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne.symm,
        mem_filter.mpr ⟨mem_univ _,even⟩⟩,nb⟩)
  have minbound : S.card ≤ K.card := by
    by_contra! lt
    obtain ⟨b,hb⟩ := sides.right_nonempty
    have bw : b ∉ W := fun h => Finset.disjoint_left.mp sides.apart (mem_filter.mp h).1 hb
    let T : Set V := {v | v ∉ K}
    obtain ⟨walk⟩ := smaller K lt (⟨x,xk⟩ : T) (⟨b,b_free hb⟩ : T)
    obtain ⟨u,v,hu,hv,edge,_⟩ := Graph189CutSides.walk_exits (G := G.induce T)
      (fun v : T => v.val ∈ W) walk xw bw
    exact v.property (exit hu hv edge)
  let Z := Y.filter (fun v => Even (G.dist x v))
  have ez : Disjoint E Z := Finset.disjoint_left.mpr (fun _ a b =>
    (mem_sdiff.mp a).2 (sub (mem_filter.mp b).1))
  have inside : E ∪ Z ⊆ regions := by
    intro v h
    rcases mem_union.mp h with he | hz
    · exact (mem_sdiff.mp he).1
    · obtain ⟨vy,ev⟩ := mem_filter.mp hz
      have ne : v ≠ x := fun eq => Finset.disjoint_left.mp sides.apart hx (eq ▸ sub vy)
      exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,ev⟩⟩
  have ezcard := card_le_card inside
  rw [card_union_of_disjoint ez] at ezcard
  have ec := card_erase_of_mem (show x ∈ univ.filter (fun y => Even (G.dist x y)) by simp)
  have capx := cap x
  change (univ.filter (fun y => Even (G.dist x y))).card ≤ k+1 at capx
  have kc : K.card ≤ P.card + E.card := card_union_le _ _
  change Z.card + S.card ≤ k + P.card
  change regions.card = _ at ec
  omega
end Graph189BoundaryDebit
end
-- Source module Graph189SoleNearestData
section
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189SoleNearestSides
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S : Finset V}
structure Witness (G : SimpleGraph V) [DecidableRel G.Adj] (A S : Finset V) (x i : V) : Prop where
  side : x∈A
  anchor : i∈S
  high : G.secondSmallestDegree ≤ G.degree x
  nonport : ∀ j∈S, ¬G.Adj j x
  two : G.dist i x=2
  unique : ∀ j∈S, G.dist j x=2 → i=j
theorem debit (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (sc : S.card ≤ G.vertexConnectivity) (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1)
    {x i : V} (w : Witness G A S x i) :
    (B.filter (G.Adj i)).card+S.card ≤ G.secondSmallestDegree+1 ∧
    ((B.filter (fun y => G.secondSmallestDegree ≤ G.degree y)).filter (fun y => ¬G.Adj i y)).card+S.card ≤ G.secondSmallestDegree := by
  classical
  let k := G.secondSmallestDegree
  let N := B.filter (G.Adj i)
  let Y := B.filter (fun y => G.secondSmallestDegree ≤ G.degree y)
  let R := Y.filter (fun y => ¬G.Adj i y)
  have smaller (T : Finset V) (h : T.card < S.card) := Graph189CutSides.connected_after_smaller_deletion
    (G:=G) T (h.trans_le sc)
  obtain ⟨v,va,pv⟩ := Graph189TwofoldCover.private_predecessor hc sides.swap w.side w.anchor
    w.two w.nonport w.unique
  have vp : i∈S.filter (G.Adj v) := by rw [pv]; exact mem_singleton_self i
  have vi : G.Adj v i := (mem_filter.mp vp).2
  have nsub : N⊆B := filter_subset _ _
  have nEven : N.filter (fun y => Even (G.dist v y))=N := filter_eq_self.mpr (by
    intro y hy
    obtain ⟨yb,iy⟩ := mem_filter.mp hy
    rw [Graph189PortDifference.cross_two hc sides va yb vi iy]
    decide)
  have left := Graph189BoundaryDebit.even_quota hc sides smaller cap nsub va
  rw [nEven,show Graph189PortLabels.support G S v={i} from pv,card_singleton] at left
  have empty : Graph189PortLabels.support G S x=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨js,e⟩ := mem_filter.mp hj
    exact w.nonport j js e.symm
  have rsub : R⊆B := (filter_subset _ _).trans (filter_subset _ _)
  have rEven : R.filter (fun y => Even (G.dist x y))=R := filter_eq_self.mpr (by
    intro y hy
    obtain ⟨ys,no⟩ := mem_filter.mp hy
    obtain ⟨yb,high⟩ := mem_filter.mp ys
    have near : G.dist y x≤4 := by
      have bound := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u:=y) (v:=x)).trans
        (diameter_le_five hc (fun v => by simpa only [Nat.add_comm] using cap v))
      have not5 : G.dist y x≠5 := by
        intro d
        rcases five_endpoints hc cap y x d with bad|bad
        · exact (not_lt_of_ge high) bad
        · exact (not_lt_of_ge w.high) bad
      omega
    rw [G.dist_comm (u:=x) (v:=y)]
    by_contra odd
    obtain ⟨j,js,e,d⟩ := Graph189TwofoldCover.odd_noncontact hc sides.swap yb w.side near odd w.nonport
    exact no (by simpa only [w.unique j js d] using e.symm))
  have right := Graph189BoundaryDebit.even_quota hc sides smaller cap rsub w.side
  rw [rEven,empty,card_empty,Nat.add_zero] at right
  exact ⟨left,right⟩
end Graph189SoleNearestSides
end
-- Source module Graph189DeepPairData
section
open SimpleGraph Finset Graph189SoleNearestSides
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189DeepCommonPair
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V}
def Deep (G : SimpleGraph V) [DecidableRel G.Adj] (A S : Finset V) (x : V) : Prop :=
  x∈A ∧ G.secondSmallestDegree ≤ G.degree x ∧ ∀i∈S, ¬G.Adj i x
theorem nearest (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1) {x y : V} (left : Deep G A S x) (right : Deep G B S y) :
    ∃a∈S,G.dist a x=2 ∧ G.dist a y=2 ∧ G.dist x y=4 := by
  have bound := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u:=x) (v:=y)).trans
    (diameter_le_five hc (fun v => by simpa only [Nat.add_comm] using cap v))
  have five : G.dist x y≠5 := by
    intro eq
    rcases five_endpoints hc cap x y eq with h|h
    · exact (not_lt_of_ge left.2.1) h
    · exact (not_lt_of_ge right.2.1) h
  obtain ⟨p,len⟩ := (hc x y).exists_walk_length_eq_dist
  obtain ⟨a,sa,hit⟩ := sides.meets left.1 right.1 p
  have wt := congrArg Walk.length (Walk.take_spec p hit)
  rw [Walk.length_append] at wt
  have l := G.dist_le (p.takeUntil a hit)
  have r := G.dist_le (p.dropUntil a hit)
  rw [G.dist_comm (u:=x) (v:=a)] at l
  have left0 : G.dist a x≠0 := fun h => Finset.disjoint_left.mp sides.left_cut left.1 ((hc.dist_eq_zero_iff.mp h) ▸ sa)
  have right0 : G.dist a y≠0 := fun h => Finset.disjoint_left.mp sides.right_cut right.1 ((hc.dist_eq_zero_iff.mp h) ▸ sa)
  have left1 : G.dist a x≠1 := fun h => left.2.2 a sa (dist_eq_one_iff_adj.mp h)
  have right1 : G.dist a y≠1 := fun h => right.2.2 a sa (dist_eq_one_iff_adj.mp h)
  exact ⟨a,sa,by omega,by omega,by omega⟩
theorem port_bound (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1) {p : V}
    (pa : p∈A) (hit : ∀i∈S,G.Adj p i) :
    (B.filter (fun v => ∃i∈S,G.Adj i v)).card ≤ G.secondSmallestDegree := by
  classical
  let T := B.filter (fun v => ∃i∈S,G.Adj i v)
  have out : p∉T := fun h => Finset.disjoint_left.mp sides.apart pa (mem_filter.mp h).1
  have bound := Graph189TwofoldCover.outside_quota cap T out
  rwa [filter_eq_self.mpr (by
    intro v hv
    obtain ⟨vb,i,si,iv⟩ := mem_filter.mp hv
    rw [Graph189PortDifference.cross_two hc sides pa vb (hit i si) iv]
    decide)] at bound
end Graph189DeepCommonPair
end
-- Source module Graph189BalancedPairCounts
section
open SimpleGraph Finset Graph189DeepCommonPair
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189BalancedPair
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {p q : V}
theorem two_contacts (hc : G.Connected) (point : ∀v,G.distEven v ≤ G.secondSmallestDegree+1)
    (sides : Graph189CutSides.CutSides G A B S) (sc : S.card ≤ G.vertexConnectivity)
    (pair : S={p,q}) (nonadj : ¬G.Adj p q) (big : 3*G.secondSmallestDegree+2 < Fintype.card V) :
    2≤(A.filter (G.Adj p)).card := by
  classical
  have ps : p∈S := by simp [pair]
  obtain ⟨⟨v,va,vp⟩,_⟩ := sides.contacts_of_minimum (fun T h =>
    Graph189CutSides.connected_after_smaller_deletion T (h.trans_le sc)) ps
  obtain ⟨w,vw,pw⟩ := Graph189CleanSideCounts.edge_triangle hc point big vp
  have wa : w∈A := by
    rcases sides.cover w with h|h|h
    · exact h
    · exact (sides.no_cross v va w h vw).elim
    · rcases (show w=p ∨ w=q by simpa [pair] using h) with e|e
      · exact (pw.ne e.symm).elim
      · exact (nonadj (e ▸ pw)).elim
  exact one_lt_card.mpr ⟨v,mem_filter.mpr ⟨va,vp.symm⟩,w,mem_filter.mpr ⟨wa,pw⟩,vw.ne⟩
end Graph189BalancedPair
end
-- Source module Graph189SmallMixedPaths
section
open SimpleGraph Finset Graph189DenseSideRoute
namespace Graph189SmallMixedPair
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {p q : V}
def ports (G : SimpleGraph V) [DecidableRel G.Adj] (W S : Finset V) := W.filter (fun x => ∃i∈S,G.Adj i x)
end Graph189SmallMixedPair
end
-- Source module Graph189PrivateSideSize
section
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189PrivateSideSize
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {p q : V}
theorem far_low_of_size (hc : G.Connected) (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1)
    (sides : Graph189CutSides.CutSides G A B S) (pair : S={p,q}) (ne : p≠q)
    (sc : S.card ≤ G.vertexConnectivity) (bigA : G.secondSmallestDegree ≤ A.card)
    {y : V} (yb : y∈B) (yp : 3 ≤ G.dist p y) (yq : 3 ≤ G.dist q y) :
    G.degree y < G.secondSmallestDegree := by
  classical
  let H := A.filter (fun x => G.secondSmallestDegree ≤ G.degree x)
  let L := univ.filter (fun x => G.degree x < G.secondSmallestDegree)
  have few : L.card≤1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra diff
    rcases degree_pair (G:=G) x y diff with h|h
    · exact (not_lt_of_ge h) (mem_filter.mp hx).2
    · exact (not_lt_of_ge h) (mem_filter.mp hy).2
  have size : S.card=2 := by simp [pair,ne]
  have ps : p∈S := by simp [pair]
  have qs : q∈S := by simp [pair]
  by_contra! high
  have all : H.filter (fun w => Even (G.dist y w))=H := filter_eq_self.mpr (by
    intro x hx
    obtain ⟨xa,xh⟩ := mem_filter.mp hx
    have pos (i : V) (si : i∈S) : G.dist x i≠0 := fun e =>
      Finset.disjoint_left.mp sides.left_cut xa ((hc.dist_eq_zero_iff.mp e).symm ▸ si)
    have eq := Graph189PrivateRepresentativeBound.cross_dist hc sides pair xa yb
    have diameter := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u:=x) (v:=y)).trans
      (diameter_le_five hc (fun w => by simpa only [Nat.add_comm] using cap w))
    have nonfive : G.dist x y≠5 := fun e =>
      (five_endpoints hc cap x y e).elim (Nat.not_lt.mpr xh) (Nat.not_lt.mpr high)
    have xp := pos p ps
    have xq := pos q qs
    rw [G.dist_comm (u:=y) (v:=x),show G.dist x y=4 by omega]
    decide)
  have support : Graph189PortLabels.support G S y=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨si,e⟩ := mem_filter.mp hi
    have d := dist_eq_one_iff_adj.mpr e.symm
    rcases (show i=p ∨ i=q by simpa [pair] using si) with rfl|rfl <;> omega
  have bd := Graph189BoundaryDebit.even_quota hc sides.swap (fun T ht =>
    Graph189CutSides.connected_after_smaller_deletion (G:=G) T (ht.trans_le sc)) cap
    (show H⊆A from filter_subset _ _) yb
  rw [all,support,size,card_empty,Nat.add_zero] at bd
  have lowA : A\H⊆L := by
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _,lt_of_not_ge (fun h => (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨(mem_sdiff.mp hw).1,h⟩))⟩
  have fewA := (card_le_card lowA).trans few
  have tot := card_sdiff_add_card_eq_card (show H⊆A from filter_subset _ _)
  omega
end Graph189PrivateSideSize
end
-- Source module Graph189PrivateContactProfile
section
open Finset SimpleGraph
namespace Graph189PrivateContactProfile
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S : Finset V} {p q : V}
theorem ports (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (pair : S={p,q}) (ne : p≠q) (sc : S.card ≤ G.vertexConnectivity)
    (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1)
    {u : V} (ua : u∈A) (up : G.Adj u p) (uq : ¬G.Adj u q) :
    (B.filter (G.Adj p)).card+1 ≤ G.secondSmallestDegree := by
  classical
  let X := B.filter (G.Adj p)
  have sz : S.card=2 := by simp [pair,ne]
  have supp : Graph189PortLabels.support G S u={p} := by
    ext i
    simp only [Graph189PortLabels.support,pair,mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨h,e⟩
      rcases h with h|h
      · exact h
      · subst i
        exact False.elim (uq e)
    · rintro rfl
      exact ⟨Or.inl rfl,up⟩
  have h := Graph189BoundaryDebit.even_quota hc sides (fun T lt =>
    Graph189CutSides.connected_after_smaller_deletion T (lt.trans_le sc)) cap
    (show X⊆B from filter_subset _ _) ua
  have yes : X.filter (fun v => Even (G.dist u v))=X := filter_eq_self.mpr (by
    intro y hy
    obtain ⟨yb,py⟩ := mem_filter.mp hy
    rw [Graph189PortDifference.cross_two hc sides ua yb up py]
    decide)
  rw [yes,supp,sz,card_singleton] at h
  change X.card+1 ≤ G.secondSmallestDegree
  omega
end Graph189PrivateContactProfile
end
-- Source module Graph189FarPrivatePort
section
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189FarPrivatePort
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S : Finset V} {p q : V}
private theorem second_layer (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (con : (G.induce (A:Set V)).Connected) {i : V} (si : i∈S)
    {x y : V} (xa : x∈A) (ya : y∈A) (ix : G.Adj i x) (iy : ¬G.Adj i y) :
    ∃w∈A, G.dist i w=2 := by
  obtain ⟨r⟩ := con (⟨x,xa⟩ : A) (⟨y,ya⟩ : A)
  obtain ⟨u,v,iu,iv,uv,_⟩ := Graph189CutSides.walk_exits (fun a : A => G.Adj i a.val) r ix iy
  have ne : i≠v.val := fun e => Finset.disjoint_left.mp sides.left_cut v.property (e ▸ si)
  have d1 := dist_eq_one_iff_adj.mpr iu
  have d2 := dist_eq_one_iff_adj.mpr (show G.Adj u.val v.val from uv)
  have lower := (hc i v.val).one_lt_dist_of_ne_of_not_adj ne iv
  have upper := hc.dist_triangle (u:=i) (v:=u.val) (w:=v.val)
  exact ⟨v.val,v.property,by omega⟩
theorem order (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (con : (G.induce (A:Set V)).Connected) (pair : S={p,q}) (ne : p≠q)
    (sc : S.card ≤ G.vertexConnectivity) (cap : ∀w,G.distEven w ≤ G.secondSmallestDegree+1)
    {x : V} (xa : x∈A) (xp : G.Adj x p) (far : 3 ≤ G.dist x q)
    (high : G.secondSmallestDegree ≤ G.degree x) (deep : ∃w∈A,¬G.Adj p w) :
    B.card+1≤2*G.secondSmallestDegree := by
  classical
  have ps : p∈S := by simp [pair]
  have qs : q∈S := by simp [pair]
  have sz : S.card=2 := by simp [pair,ne]
  have xq : ¬G.Adj x q := fun h => by have e := dist_eq_one_iff_adj.mpr h; omega
  obtain ⟨z,za,no⟩ := deep
  obtain ⟨w,wa,dw⟩ := second_layer hc sides con ps xa za xp.symm no
  let T := B.filter (fun y => G.dist p y=2)
  have evT (v : V) (h : v∈insert w T) : Even (G.dist p v) := by
    rcases mem_insert.mp h with rfl|h
    · simp [dw]
    · rw [(mem_filter.mp h).2]
      decide
  have pw : p∉insert w T := by
    intro h
    rcases mem_insert.mp h with rfl|pt
    · exact Finset.disjoint_left.mp sides.left_cut wa ps
    · exact Finset.disjoint_left.mp sides.right_cut (mem_filter.mp pt).1 ps
  have wt : w∉T := fun h => Finset.disjoint_left.mp sides.apart wa (mem_filter.mp h).1
  have shell := Graph189TwofoldCover.outside_quota cap (insert w T) pw
  rw [filter_eq_self.mpr evT,card_insert_of_notMem wt] at shell
  let E := B.filter (fun y => Even (G.dist x y))
  have support : Graph189PortLabels.support G S x={p} := by
    ext v
    simp only [Graph189PortLabels.support,pair,mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨h,e⟩
      rcases h with h|h
      · exact h
      · subst v
        exact False.elim (xq e)
    · rintro rfl
      exact ⟨Or.inl rfl,xp⟩
  have second := Graph189BoundaryDebit.even_quota hc sides (fun D n =>
    Graph189CutSides.connected_after_smaller_deletion (G:=G) D (n.trans_le sc)) cap (Subset.rfl : B⊆B) xa
  rw [support,card_singleton,sz] at second
  change E.card+2 ≤ G.secondSmallestDegree+1 at second
  let L := B.filter (fun y => G.degree y < G.secondSmallestDegree)
  have lowCount : L.card≤1 := by
    apply card_le_one.mpr
    intro a ha b hb
    by_contra diff
    exact (degree_pair (G:=G) a b diff).elim
      (fun h => (not_lt_of_ge h) (mem_filter.mp ha).2) (fun h => (not_lt_of_ge h) (mem_filter.mp hb).2)
  have covers : B⊆(T∪E)∪L := by
    intro y yb
    by_cases h : G.degree y < G.secondSmallestDegree
    · exact mem_union_right _ (mem_filter.mpr ⟨yb,h⟩)
    apply mem_union_left
    by_cases two : G.dist p y=2
    · exact mem_union_left _ (mem_filter.mpr ⟨yb,two⟩)
    apply mem_union_right
    refine mem_filter.mpr ⟨yb,?_⟩
    have pos (a : V) (sa : a∈S) : G.dist a y≠0 := fun e =>
      Finset.disjoint_left.mp sides.right_cut yb ((hc.dist_eq_zero_iff.mp e) ▸ sa)
    by_cases one : G.dist p y=1
    · rw [Graph189PortDifference.cross_two hc sides xa yb xp (dist_eq_one_iff_adj.mp one)]
      decide
    have eq := Graph189PrivateRepresentativeBound.cross_dist hc sides pair xa yb
    rw [dist_eq_one_iff_adj.mpr xp] at eq
    have pp := pos p ps
    have qq := pos q qs
    have upper := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u:=x) (v:=y)).trans
      (diameter_le_five hc (fun v => by simpa only [Nat.add_comm] using cap v))
    have notFive : G.dist x y≠5 := fun e => (five_endpoints hc cap x y e).elim (Nat.not_lt.mpr high) h
    rw [show G.dist x y=4 by omega]
    decide
  have total := (card_le_card covers).trans (card_union_le _ _)
  have inner := card_union_le T E
  omega
end Graph189FarPrivatePort
end
-- Source module Graph189ShallowMixedCensus
section
open SimpleGraph Finset Graph189DeepCommonPair
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189ShallowMixedPair
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {p q : V}
private theorem side_floor (sides : Graph189CutSides.CutSides G A B S)
    (pair : S={p,q}) {x : V} (xa : x∈A) (miss : ¬G.Adj x q) : G.degree x ≤ A.card := by
  classical
  have inc : insert x (G.neighborFinset x)⊆insert p A := by
    intro y hy
    rcases mem_insert.mp hy with eq|yn
    · exact mem_insert_of_mem (eq.symm ▸ xa)
    have e := (G.mem_neighborFinset _ _).mp yn
    rcases sides.cover y with ya|yb|ys
    · exact mem_insert_of_mem ya
    · exact (sides.no_cross x xa y yb e).elim
    · rcases (show y=p ∨ y=q by simpa [pair] using ys) with h|h
      · exact mem_insert.mpr (Or.inl h)
      · exact (miss (h ▸ e)).elim
  have count := (card_le_card inc).trans (card_insert_le p A)
  rw [card_insert_of_notMem (by simp),G.card_neighborFinset_eq_degree] at count
  omega
private theorem representatives (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (pair : S={p,q}) (ne : p≠q) (sc : S.card ≤ G.vertexConnectivity) (con : (G.induce (A:Set V)).Connected)
    (point : ∀v,G.distEven v ≤ G.secondSmallestDegree+1) (largeB : 2*G.secondSmallestDegree ≤ B.card)
    (shallow : ∀x∈A,G.secondSmallestDegree ≤ G.degree x → ∃i∈S,G.Adj i x)
    (privateP : ∃x∈A,G.Adj x p ∧ ¬G.Adj x q) (privateQ : ∃x∈A,G.Adj x q ∧ ¬G.Adj x p) :
    (∃u∈A,G.dist u p=1 ∧ G.dist u q=2) ∧
    (∀x∈A,G.secondSmallestDegree ≤ G.degree x → G.Adj x p → ¬G.Adj x q → G.dist q x=2) := by
  classical
  let k := G.secondSmallestDegree
  have qs : q∈S := by simp [pair]
  obtain ⟨v,va,vq,vp⟩ := privateQ
  have atTwo (x : V) (xa : x∈A) (xh : k ≤ G.degree x) (xp : G.Adj x p) (xq : ¬G.Adj x q) : G.dist x q=2 := by
    have d := (hc x q).one_lt_dist_of_ne_of_not_adj
      (fun e => disjoint_left.mp sides.left_cut xa (e.symm ▸ qs)) xq
    by_contra! no
    have bad := Graph189FarPrivatePort.order hc sides con pair ne sc point xa xp (by omega) xh
      ⟨v,va,fun e => vp e.symm⟩
    omega
  refine ⟨?_,fun x xa xh xp xq => (G.dist_comm (u:=q) (v:=x)).trans (atTwo x xa xh xp xq)⟩
  by_cases choice : ∃x∈A,k ≤ G.degree x ∧ G.Adj x p ∧ ¬G.Adj x q
  · obtain ⟨x,xa,xh,xp,xq⟩ := choice
    exact ⟨x,xa,dist_eq_one_iff_adj.mpr xp,atTwo x xa xh xp xq⟩
  obtain ⟨x,xa,xp,xq⟩ := privateP
  have low : G.degree x < k := lt_of_not_ge (fun h => choice ⟨x,xa,h,xp,xq⟩)
  have xv : x≠v := fun e => xq (e.symm ▸ vq)
  obtain ⟨w⟩ := con (⟨x,xa⟩ : A) (⟨v,va⟩ : A)
  have live : 0 < w.length := Nat.pos_of_ne_zero (fun h => xv (congrArg Subtype.val (Walk.length_eq_zero_iff.mp h).eq))
  let y := w.getVert 1
  have xy : G.Adj x y.val := by
    have h := w.adj_getVert_succ (i:=0) live
    simpa [y] using h
  have high := (degree_pair (G:=G) y.val x xy.ne.symm).resolve_right (not_le.mpr low)
  have yq : G.Adj y.val q := by
    by_contra no
    obtain ⟨i,si,iy⟩ := shallow y.val y.property high
    rcases (show i=p ∨ i=q by simpa [pair] using si) with eq|eq
    · exact choice ⟨y.val,y.property,high,(eq ▸ iy).symm,no⟩
    · exact no ((eq ▸ iy).symm)
  exact ⟨x,xa,dist_eq_one_iff_adj.mpr xp,Graph189LowDegreeTwo.two_edges xy yq
    (fun e => disjoint_left.mp sides.left_cut xa (e.symm ▸ qs)) xq⟩
theorem census_with_ports (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (pair : S={p,q}) (ne : p≠q) (nonadj : ¬G.Adj p q) (sc : S.card ≤ G.vertexConnectivity)
    (con : (G.induce (A:Set V)).Connected) (point : ∀v,G.distEven v ≤ G.secondSmallestDegree+1)
    (largeB : 2*G.secondSmallestDegree ≤ B.card) (shallow : ∀x∈A,G.secondSmallestDegree ≤ G.degree x → ∃i∈S,G.Adj i x)
    (free : ∀x∈B,¬(G.Adj x p ∧ G.Adj x q)) (common : ∃x∈A,∀i∈S,G.Adj x i)
    (privateP : ∃x∈A,G.Adj x p ∧ ¬G.Adj x q) (privateQ : ∃x∈A,G.Adj x q ∧ ¬G.Adj x p) :
    G.secondSmallestDegree ≤ A.card ∧
      2*Fintype.card V≤6*G.secondSmallestDegree+(B.filter (fun y => ∃i∈S,G.Adj i y)).card ∧
      (B.filter (fun y => ∃i∈S,G.Adj i y)).card ≤ G.secondSmallestDegree := by
  classical
  let k := G.secondSmallestDegree
  let AP := A.filter (G.Adj p)
  let AQ := A.filter (G.Adj q)
  let C := AP∩AQ
  let P := B.filter (fun y => ∃i∈S,G.Adj i y)
  let E (i : V) := univ.filter (fun y => Even (G.dist i y))
  let W := B.filter (fun y => G.dist p y=2 ∧ G.dist q y=2)
  let T := B.filter (fun y => 3 ≤ G.dist p y ∧ 3 ≤ G.dist q y)
  let L := univ.filter (fun x => G.degree x < k)
  let LA := A∩L
  have reversePair := pair.trans (Finset.pair_comm _ _)
  have ps : p∈S := by simp [pair]
  have qs : q∈S := by simp [pair]
  have sz : S.card=2 := by simp [pair,ne]
  have flip (x : V) (xb : x∈B) (both : G.Adj x q ∧ G.Adj x p) : False := free x xb both.symm
  have contact (i : V) (si : i∈S) := (sides.contacts_of_minimum (fun X h =>
    Graph189CutSides.connected_after_smaller_deletion X (h.trans_le sc)) si).2
  obtain ⟨u,ub,up⟩ := contact p ps
  obtain ⟨v,vb,vq⟩ := contact q qs
  have cp := Graph189PrivateContactProfile.ports hc sides.swap pair ne sc point ub up
    (fun uq => free u ub ⟨up,uq⟩)
  have cq := Graph189PrivateContactProfile.ports hc sides.swap reversePair ne.symm sc point vb vq
    (fun vp => flip v vb ⟨vq,vp⟩)
  change AP.card+1 ≤ k at cp
  change AQ.card+1 ≤ k at cq
  have low : L.card≤1 := card_le_one.mpr (by
    intro x hx y hy
    by_contra d
    rcases degree_pair (G:=G) x y d with h|h
    · exact (not_lt_of_ge h) (mem_filter.mp hx).2
    · exact (not_lt_of_ge h) (mem_filter.mp hy).2)
  have leftSub : A⊆(AP∪AQ)∪LA := by
    intro x xa
    by_cases high : k ≤ G.degree x
    · obtain ⟨i,si,ix⟩ := shallow x xa high
      apply mem_union_left
      rcases (show i=p ∨ i=q by simpa [pair] using si) with rfl|rfl
      · exact mem_union_left _ (mem_filter.mpr ⟨xa,ix⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨xa,ix⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨xa,mem_filter.mpr ⟨mem_univ _,lt_of_not_ge high⟩⟩)
  have sumA := (card_le_card leftSub).trans (card_union_le _ _)
  have interA := card_union_add_card_inter AP AQ
  change (AP∪AQ).card+C.card=AP.card+AQ.card at interA
  have aBound : A.card+C.card+2≤2*k+LA.card := by omega
  obtain ⟨u,ua,iu,notU⟩ := privateP
  obtain ⟨v,va,iv,notV⟩ := privateQ
  have uv : u≠v := fun h => notU (h.symm ▸ iv)
  have bigA : k ≤ A.card := by
    rcases degree_pair (G:=G) u v uv with h|h
    · exact h.trans (side_floor sides pair ua notU)
    · exact h.trans (side_floor sides reversePair va notV)
  have smallT : T⊆L := by
    intro y yh
    obtain ⟨yb,yp,yq⟩ := mem_filter.mp yh
    exact mem_filter.mpr ⟨mem_univ _,Graph189PrivateSideSize.far_low_of_size hc point sides pair ne sc bigA yb yp yq⟩
  have apart : Disjoint LA T := sides.apart.mono inter_subset_left (filter_subset _ _)
  have lowUnion : LA ∪ T ⊆ L := union_subset inter_subset_right smallT
  have singleLow := (card_le_card lowUnion).trans low
  rw [card_union_of_disjoint apart] at singleLow
  obtain ⟨⟨e,ea,ep,eq⟩,pNear⟩ := representatives hc sides pair ne sc con point largeB shallow
    ⟨u,ua,iu,notU⟩ ⟨v,va,iv,notV⟩
  obtain ⟨⟨f,fa,fq,fp⟩,qNear⟩ := representatives hc sides reversePair ne.symm sc con point largeB shallow
    ⟨v,va,iv,notV⟩ ⟨u,ua,iu,notU⟩
  have privateBound := Graph189PrivateRepresentativeBound.order hc sides pair point ea ep eq fa fp fq
  change B.card+_+2≤2*k+W.card+T.card at privateBound
  have unionAll : (univ:Finset V)⊆(A∪B)∪S := by
    intro x _
    rcases sides.cover x with a|b|s
    · exact mem_union_left _ (mem_union_left _ a)
    · exact mem_union_left _ (mem_union_right _ b)
    · exact mem_union_right _ s
  have real := (card_le_card unionAll).trans (card_union_le _ _)
  rw [card_univ,sz] at real
  have ab := card_union_le A B
  have first : Fintype.card V+C.card+1≤4*k+W.card := by omega
  obtain ⟨g,ga,cg⟩ := common
  have dist := Graph189LowDegreeTwo.two_edges (cg p ps).symm (cg q qs) ne nonadj
  have rev := (G.dist_comm (u:=q) (v:=p)).trans dist
  have ports : P.card ≤ k := port_bound hc sides point ga cg
  have doubles : insert p (insert q W) ⊆ E p∩E q := by
    intro x hx
    rcases mem_insert.mp hx with same|h
    · subst x
      exact mem_inter.mpr ⟨by simp [E],by simp [E,rev]⟩
    rcases mem_insert.mp h with same|h
    · subst x
      exact mem_inter.mpr ⟨by simp [E,dist],by simp [E]⟩
    obtain ⟨_,px,qx⟩ := mem_filter.mp h
    exact mem_inter.mpr ⟨by simp [E,px],by simp [E,qx]⟩
  have pOut : p∉insert q W := fun h => (mem_insert.mp h).elim ne (fun h =>
    disjoint_left.mp sides.right_cut (mem_filter.mp h).1 ps)
  have qOut : q∉W := fun h => disjoint_left.mp sides.right_cut (mem_filter.mp h).1 qs
  have overlap := card_le_card doubles
  rw [card_insert_of_notMem pOut,card_insert_of_notMem qOut] at overlap
  have cover : univ⊆(((E p∪E q)∪C)∪P)∪L := by
    intro x _
    by_cases high : k ≤ G.degree x
    swap
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,lt_of_not_ge high⟩)
    apply mem_union_left
    rcases sides.cover x with xa|xb|xs
    · apply mem_union_left
      by_cases px : G.Adj p x
      · by_cases qx : G.Adj q x
        · exact mem_union_right _ (mem_inter.mpr ⟨mem_filter.mpr ⟨xa,px⟩,mem_filter.mpr ⟨xa,qx⟩⟩)
        · have d := pNear x xa high px.symm (fun h => qx h.symm)
          exact mem_union_left _ (mem_union_right _ (by simp [E,d]))
      · obtain ⟨i,si,ix⟩ := shallow x xa high
        have qx : G.Adj q x := by
          rcases (show i=p ∨ i=q by simpa [pair] using si) with h|h
          · exact (px (h ▸ ix)).elim
          · exact h ▸ ix
        have d := qNear x xa high qx.symm (fun h => px h.symm)
        exact mem_union_left _ (mem_union_left _ (by simp [E,d]))
    · by_cases port : ∃i∈S,G.Adj i x
      · exact mem_union_right _ (mem_filter.mpr ⟨xb,port⟩)
      have notFar : x∉T := fun h => (not_lt_of_ge high) (mem_filter.mp (smallT h)).2
      have depth (i : V) (si : i∈S) : 1 < G.dist i x := (hc i x).one_lt_dist_of_ne_of_not_adj
        (fun h => disjoint_left.mp sides.right_cut xb (h ▸ si)) (fun e => port ⟨i,si,e⟩)
      have hP := depth p ps
      have hQ := depth q qs
      have both : ¬(3 ≤ G.dist p x ∧ 3 ≤ G.dist q x) := fun h => notFar (mem_filter.mpr ⟨xb,h⟩)
      apply mem_union_left
      apply mem_union_left
      rcases (show G.dist p x=2 ∨ G.dist q x=2 by omega) with h|h
      · exact mem_union_left _ (by simp [E,h])
      · exact mem_union_right _ (by simp [E,h])
    · apply mem_union_left
      apply mem_union_left
      rcases (show x=p ∨ x=q by simpa [pair] using xs) with rfl|rfl
      · exact mem_union_left _ (by simp [E])
      · exact mem_union_right _ (by simp [E])
  have c1 := (card_le_card cover).trans (card_union_le _ _)
  rw [card_univ] at c1
  have c2 := card_union_le ((E p∪E q)∪C) P
  have c3 := card_union_le (E p∪E q) C
  have add := card_union_add_card_inter (E p) (E q)
  have ep' : (E p).card ≤ k+1 := point p
  have eq' : (E q).card ≤ k+1 := point q
  refine ⟨bigA,?_,ports⟩
  change 2*Fintype.card V≤6*k+P.card
  omega
end Graph189ShallowMixedPair
end
-- Source module Graph189CleanPairOrder
section
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189CleanPairOrder
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S : Finset V} {p q : V}
theorem nonport_order (hc : G.Connected) (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1)
    (sides : Graph189CutSides.CutSides G A B S) (pair : S={p,q}) (ne : p≠q)
    (sc : S.card ≤ G.vertexConnectivity) (big : 3*G.secondSmallestDegree+2 < Fintype.card V)
    (clean : Graph189CleanSideCounts.Clean G A p q)
    :
    Fintype.card V + (A.filter (fun x => G.dist p x≠1 ∧ G.dist q x≠1)).card+
      (B.filter (fun x => G.dist p x≠1 ∧ G.dist q x≠1)).card+
      (B.filter (fun x => G.dist p x=1 ∧ G.dist q x=1)).card ≤ 4*G.secondSmallestDegree+2 := by
  classical
  have size : S.card=2 := by simp [pair,ne]
  obtain ⟨⟨u,ua,up,uq⟩,⟨v,va,vp,vq⟩⟩ := Graph189CleanSideCounts.representatives hc sides pair ne sc cap big clean
  have rep := Graph189PrivateRepresentativeBound.order hc sides pair cap ua up uq va vp vq
  have anc := Graph189CleanSideCounts.anchors hc sides pair cap clean
  let H := A.filter (fun x => G.secondSmallestDegree ≤ G.degree x)
  let F := B.filter (fun y => 3 ≤ G.dist p y ∧ 3 ≤ G.dist q y)
  let L := univ.filter (fun x => G.degree x < G.secondSmallestDegree)
  have few : L.card≤1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra diff
    rcases degree_pair (G:=G) x y diff with h|h
    · exact (not_lt_of_ge h) (mem_filter.mp hx).2
    · exact (not_lt_of_ge h) (mem_filter.mp hy).2
  have sideSize (x : V) (ax : x∈A) (high : G.secondSmallestDegree ≤ G.degree x) :
      G.secondSmallestDegree ≤ A.card := by
    have priv : ¬G.Adj x p ∨ ¬G.Adj x q := by
      by_cases xp : G.Adj x p
      · exact Or.inr (fun xq => clean.private_ports x ax ⟨xp,xq⟩)
      · exact Or.inl xp
    have cutBound (i j : V) (members : ∀w∈S,w=i ∨ w=j) (miss : ¬G.Adj x j) :
        G.degree x ≤ A.card := by
      have inc : G.neighborFinset x⊆insert i (A.erase x) := by
        intro w hw
        have e := (G.mem_neighborFinset _ _).mp hw
        rcases sides.cover w with aw|bw|sw
        · exact mem_insert_of_mem (mem_erase.mpr ⟨e.ne.symm,aw⟩)
        · exact (sides.no_cross x ax w bw e).elim
        · rcases members w sw with rfl|rfl
          · exact mem_insert_self _ _
          · exact (miss e).elim
      have h := (card_le_card inc).trans (card_insert_le i _)
      rw [G.card_neighborFinset_eq_degree] at h
      have er := card_erase_add_one ax
      omega
    have members (w : V) (sw : w∈S) : w=p ∨ w=q := by simpa [pair] using sw
    rcases priv with l|r
    · exact high.trans (cutBound q p (fun w sw => (members w sw).symm) l)
    · exact high.trans (cutBound p q members r)
  have distinct : u≠v := by rintro rfl; omega
  have bigA : G.secondSmallestDegree ≤ A.card := (degree_pair (G:=G) u v distinct).elim
    (sideSize u ua) (sideSize v va)
  have ps : p∈S := by simp [pair]
  have qs : q∈S := by simp [pair]
  have far : F⊆L := by
    intro y hy
    obtain ⟨yb,yp,yq⟩ := mem_filter.mp hy
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    by_contra! high
    have all : H.filter (fun w => Even (G.dist y w))=H := filter_eq_self.mpr (by
      intro x hx
      obtain ⟨xa,xh⟩ := mem_filter.mp hx
      have pos (i : V) (si : i∈S) : G.dist x i≠0 := fun e =>
        Finset.disjoint_left.mp sides.left_cut xa ((hc.dist_eq_zero_iff.mp e).symm ▸ si)
      have eq := Graph189PrivateRepresentativeBound.cross_dist hc sides pair xa yb
      have diameter := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u:=x) (v:=y)).trans
        (diameter_le_five hc (fun w => by simpa only [Nat.add_comm] using cap w))
      have nonfive : G.dist x y≠5 := fun e =>
        (five_endpoints hc cap x y e).elim (Nat.not_lt.mpr xh) (Nat.not_lt.mpr high)
      have xp := pos p ps
      have xq := pos q qs
      rw [G.dist_comm (u:=y) (v:=x),show G.dist x y=4 by omega]
      decide)
    have support : Graph189PortLabels.support G S y=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨si,e⟩ := mem_filter.mp hi
      have d := dist_eq_one_iff_adj.mpr e.symm
      rcases (show i=p ∨ i=q by simpa [pair] using si) with rfl|rfl <;> omega
    have bd := Graph189BoundaryDebit.even_quota hc sides.swap (fun T ht =>
      Graph189CutSides.connected_after_smaller_deletion (G:=G) T (ht.trans_le sc)) cap
      (show H⊆A from filter_subset _ _) yb
    rw [all,support,size,card_empty,Nat.add_zero] at bd
    have lowA : A\H⊆L := by
      intro w hw
      exact mem_filter.mpr ⟨mem_univ _,lt_of_not_ge (fun h => (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨(mem_sdiff.mp hw).1,h⟩))⟩
    have fewA := (card_le_card lowA).trans few
    have tot := card_sdiff_add_card_eq_card (show H⊆A from filter_subset _ _)
    omega
  have cut : A\H⊆L := by
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _,lt_of_not_ge (fun h => (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨(mem_sdiff.mp hw).1,h⟩))⟩
  have dis : Disjoint (A\H) F := sides.apart.mono sdiff_subset (filter_subset _ _)
  have lowSum := (card_le_card (union_subset cut far)).trans few
  rw [card_union_of_disjoint dis] at lowSum
  have sumA := card_sdiff_add_card_eq_card (show H⊆A from filter_subset _ _)
  have all : (univ : Finset V) ⊆ (A∪B)∪S := by
    intro a _
    rcases sides.cover a with h|h|h
    · exact mem_union_left _ (mem_union_left _ h)
    · exact mem_union_left _ (mem_union_right _ h)
    · exact mem_union_right _ h
  have total := (card_le_card all).trans (card_union_le _ _)
  rw [card_univ,size] at total
  have VAB := card_union_le A B
  let R := A.filter (fun x => G.dist p x≠1 ∧ G.dist q x≠1)
  let D := A.filter (fun x => G.secondSmallestDegree ≤ G.degree x ∧ G.dist p x≠1 ∧ G.dist q x≠1)
  have incl : R⊆D∪(A\H) := by
    intro w hw
    obtain ⟨wa,a,b⟩ := mem_filter.mp hw
    by_cases hi : G.secondSmallestDegree ≤ G.degree w
    · exact mem_union_left _ (mem_filter.mpr ⟨wa,hi,a,b⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨wa,fun h => hi (mem_filter.mp h).2⟩)
  have r := (card_le_card incl).trans (card_union_le _ _)
  dsimp only [R,D,H,F] at r lowSum sumA
  omega
end Graph189CleanPairOrder
end
-- Source module Graph189CommonContactDebit
section
open Finset SimpleGraph
namespace Graph189PrivateContactProfile
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S : Finset V} {p q : V}
theorem order_of_common (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (pair : S = {p, q}) (ne : p ≠ q) (sc : S.card ≤ G.vertexConnectivity)
    (point : ∀ v, G.distEven v ≤ G.secondSmallestDegree + 1)
    (free : ∀ x ∈ B, ¬ (G.Adj x p ∧ G.Adj x q))
    (common : ∃ x ∈ A, ∀ i ∈ S, G.Adj x i) :
    A.card + 3 ≤ 2 * G.secondSmallestDegree +
      (A.filter (fun x => G.dist p x ≠ 1 ∧ G.dist q x ≠ 1)).card := by
  classical
  let P := A.filter (G.Adj p)
  let Q := A.filter (G.Adj q)
  let R := A.filter (fun x => G.dist p x ≠ 1 ∧ G.dist q x ≠ 1)
  have ps : p ∈ S := by simp [pair]
  have qs : q ∈ S := by simp [pair]
  have contact (i : V) (si : i ∈ S) := (sides.contacts_of_minimum (fun T h =>
    Graph189CutSides.connected_after_smaller_deletion T (h.trans_le sc)) si).2
  obtain ⟨x, xb, xp⟩ := contact p ps
  obtain ⟨y, yb, yq⟩ := contact q qs
  have pbound : P.card + 1 ≤ G.secondSmallestDegree :=
    ports hc sides.swap pair ne sc point xb xp (fun xq => free x xb ⟨xp, xq⟩)
  have qbound : Q.card + 1 ≤ G.secondSmallestDegree :=
    ports hc sides.swap (pair.trans (Finset.pair_comm _ _)) ne.symm sc point
      yb yq (fun yp => free y yb ⟨yp, yq⟩)
  obtain ⟨z, za, both⟩ := common
  have overlap : 1 ≤ (P ∩ Q).card := card_pos.mpr ⟨z, mem_inter.mpr
    ⟨mem_filter.mpr ⟨za, (both p ps).symm⟩, mem_filter.mpr ⟨za, (both q qs).symm⟩⟩⟩
  have cover : A ⊆ (P ∪ Q) ∪ R := by
    intro b ba
    by_cases bp : G.Adj p b
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ba, bp⟩))
    by_cases bq : G.Adj q b
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ba, bq⟩))
    exact mem_union_right _ (mem_filter.mpr
      ⟨ba, fun h => bp (dist_eq_one_iff_adj.mp h), fun h => bq (dist_eq_one_iff_adj.mp h)⟩)
  have size := (card_le_card cover).trans (card_union_le _ _)
  have union := card_union_add_card_inter P Q
  change A.card + 3 ≤ 2 * G.secondSmallestDegree + R.card
  omega
end Graph189PrivateContactProfile
end
-- Source module Graph189SmallMixedOrders
section
open SimpleGraph Finset Graph189DeepCommonPair
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189SmallMixedPair
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {p q : V}
omit [Nontrivial V] [DecidableRel G.Adj] in
theorem total (sides : Graph189CutSides.CutSides G A B S) (size : S.card=2) :
    A.card+B.card+2=Fintype.card V := by
  have all : A∪B∪S=univ := eq_univ_of_forall (by
    intro u
    rcases sides.cover u with h|h|h
    · exact mem_union_left _ (mem_union_left _ h)
    · exact mem_union_left _ (mem_union_right _ h)
    · exact mem_union_right _ h)
  have count := congrArg Finset.card all
  rwa [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨sides.left_cut,sides.right_cut⟩),
    card_union_of_disjoint sides.apart,size,card_univ] at count
end Graph189SmallMixedPair
end
-- Source module Graph189DirtySideOrder
section
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189DirtySideOrder
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {p q : V}
theorem order (hc : G.Connected) (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1)
    (sides : Graph189CutSides.CutSides G A B S) (pair : S={p,q}) (ne : p≠q)
    (sc : S.card ≤ G.vertexConnectivity) (con : (G.induce (A:Set V)).Connected)
    (privateA : ∀x∈A,¬(G.Adj x p ∧ G.Adj x q))
    (dirty : ¬Graph189CleanSideCounts.Clean G A p q) : B.card+1≤2*G.secondSmallestDegree := by
  classical
  by_contra tooMany
  apply dirty
  have ps : p∈S := by simp [pair]
  have qs : q∈S := by simp [pair]
  have sz : S.card=2 := by simp [pair,ne]
  have contact (i : V) (si : i∈S) := (sides.contacts_of_minimum (fun T h =>
    Graph189CutSides.connected_after_smaller_deletion (G:=G) T (h.trans_le sc)) si).1
  have farPort {i j : V} (pair' : S={i,j}) (ij : i≠j)
      (free : ∀x∈A,¬(G.Adj x i ∧ G.Adj x j))
      {x : V} (xa : x∈A) (high : G.secondSmallestDegree ≤ G.degree x) (xi : G.Adj x i) :
      G.dist j x=2 := by
    have js : j∈S := by simp [pair']
    have noZero : G.dist j x≠0 := fun h => Finset.disjoint_left.mp sides.left_cut xa
      ((hc.dist_eq_zero_iff.mp h) ▸ js)
    have noOne : G.dist j x≠1 := fun h => free x xa ⟨xi,(dist_eq_one_iff_adj.mp h).symm⟩
    by_contra nt
    obtain ⟨v,va,vj⟩ := contact j js
    exact tooMany (Graph189FarPrivatePort.order hc sides con pair' ij sc cap xa xi (by
      rw [G.dist_comm (u:=x) (v:=j)]; omega) high ⟨v,va,fun iv => free v va ⟨iv.symm,vj⟩⟩)
  have nonport {x : V} (xa : x∈A) (high : G.secondSmallestDegree ≤ G.degree x)
      (xp : G.dist p x≠1) (xq : G.dist q x≠1) : G.dist p x=2 ∧ G.dist q x=2 := by
    have pos (i : V) (si : i∈S) : G.dist i x≠0 := fun h => Finset.disjoint_left.mp sides.left_cut xa
      ((hc.dist_eq_zero_iff.mp h) ▸ si)
    have dp := pos p ps
    have dq := pos q qs
    have meet : G.dist p x=2 ∨ G.dist q x=2 := by
      by_contra! miss
      have low := Graph189PrivateSideSize.far_low_of_size hc cap sides.swap pair ne sc (by omega) xa (by omega) (by omega)
      omega
    have sole {i : V} (w : Graph189SoleNearestSides.Witness G A S x i) : False := by
      obtain ⟨ports,remote⟩ := Graph189SoleNearestSides.debit hc sides sc cap w
      rw [sz] at ports remote
      let H := B.filter (fun y => G.secondSmallestDegree ≤ G.degree y)
      have pop := card_filter_add_card_filter_not (s:=H) (p:=G.Adj i)
      have marked := card_le_card (filter_subset_filter (G.Adj i) (show H⊆B from filter_subset _ _))
      have lowCount : (B\H).card≤1 := by
        apply card_le_one.mpr
        intro u hu v hv
        by_contra diff
        exact (degree_pair (G:=G) u v diff).elim
          (fun uh => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,uh⟩))
          (fun vh => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,vh⟩))
      have total := card_sdiff_add_card_eq_card (show H⊆B from filter_subset _ _)
      change (H.filter (fun t => ¬G.Adj i t)).card+2 ≤ G.secondSmallestDegree at remote
      omega
    have noport (i : V) (si : i∈S) (e : G.Adj i x) : False := by
      have h := dist_eq_one_iff_adj.mpr e
      rcases (show i=p ∨ i=q by simpa [pair] using si) with ip|iq
      · exact xp (ip ▸ h)
      · exact xq (iq ▸ h)
    by_contra fail
    rcases meet with hp|hq
    · apply sole (i:=p) ⟨xa,ps,high,noport,hp,?_⟩
      intro j js metric
      rcases (show j=p ∨ j=q by simpa [pair] using js) with e|e
      · exact e.symm
      · exact (fail ⟨hp,e ▸ metric⟩).elim
    · apply sole (i:=q) ⟨xa,qs,high,noport,hq,?_⟩
      intro j js metric
      rcases (show j=p ∨ j=q by simpa [pair] using js) with e|e
      · exact (fail ⟨e ▸ metric,hq⟩).elim
      · exact e.symm
  refine ⟨privateA,?_,fun x xa hi xp xq => nonport xa hi xp xq⟩
  intro x xa hi
  by_cases xp : G.Adj p x
  · exact Or.inr (farPort pair ne privateA xa hi xp.symm)
  by_cases xq : G.Adj q x
  · exact Or.inl (farPort (i:=q) (j:=p) (by simpa [Finset.pair_comm] using pair) ne.symm
      (fun y ya h => privateA y ya h.symm) xa hi xq.symm)
  exact Or.inl (nonport xa hi (fun e => xp (dist_eq_one_iff_adj.mp e))
    (fun e => xq (dist_eq_one_iff_adj.mp e))).1
end Graph189DirtySideOrder
end
-- Source module Graph189ConnectivityDegree
section
open SimpleGraph Finset
namespace Graph189CutSides
variable {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem connectivity_le_degree (z : V) : G.vertexConnectivity ≤ G.degree z := by
  classical
  let S := G.neighborFinset z
  have sz : S.card=G.degree z := G.card_neighborFinset_eq_degree z
  have convention : G.vertexConnectivity ≤ Fintype.card V-1 := by
    unfold vertexConnectivity
    rw [if_neg (not_le.mpr (Fintype.one_lt_card (α:=V)))]
    exact Nat.sInf_le ⟨univ.erase z,by simp,Or.inr (by simp)⟩
  by_contra! fail
  have conn := connected_after_smaller_deletion (G:=G) S (sz ▸ fail)
  let W := {v : V | v ∉ S}
  let z' : W := ⟨z, show z ∉ G.neighborFinset z by simp⟩
  have card : 1 < Fintype.card W := by
    have same : W = ((Sᶜ : Finset V) : Set V) := by ext v; simp [W]
    rw [Fintype.card_congr (Equiv.setCongr same)]
    change 1 < Fintype.card (Sᶜ : Finset V)
    rw [Fintype.card_coe,Finset.card_compl]
    omega
  let _ : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp card
  obtain ⟨w,edge⟩ := conn.preconnected.exists_adj_of_nontrivial z'
  exact w.property ((G.mem_neighborFinset z w.val).mpr edge)
end Graph189CutSides
end
-- Source module Graph189ShallowCommonOrder
section
open SimpleGraph Finset Graph189DeepCommonPair
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189ShallowCommonOrder
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V}
theorem offset (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    {z c : V} (za : z∈A) (ca : c∈A) (zc : G.Adj z c)
    (no : ∀ i∈S,¬G.Adj z i) (hit : ∀i∈S,G.Adj c i) (v : V) (vb : v∈B) :
    G.dist z v=G.dist c v+1 := by
  obtain ⟨w,len⟩ := (hc z v).exists_walk_length_eq_dist
  obtain ⟨a,sa,atA⟩ := sides.meets za vb w
  have wt := congrArg Walk.length (Walk.take_spec w atA)
  rw [Walk.length_append] at wt
  have l := G.dist_le (w.takeUntil a atA)
  have r := G.dist_le (w.dropUntil a atA)
  have ne : z≠a := fun eq => Finset.disjoint_left.mp sides.left_cut za (eq.symm ▸ sa)
  have lo := (hc z a).one_lt_dist_of_ne_of_not_adj ne (no a sa)
  have cv := hc.dist_triangle (u:=c) (v:=a) (w:=v)
  rw [dist_eq_one_iff_adj.mpr (hit a sa)] at cv
  have zv := hc.dist_triangle (u:=z) (v:=c) (w:=v)
  rw [dist_eq_one_iff_adj.mpr zc] at zv
  omega
theorem no_high (sides : Graph189CutSides.CutSides G A B S) (sc : S.card ≤ G.vertexConnectivity)
    (sz : S.card=2) (high : ¬ ∃x∈A,G.secondSmallestDegree ≤ G.degree x) :
    ∃x∈A, G.degree x=2 := by
  classical
  push_neg at high
  obtain ⟨x,xa⟩ := sides.left_nonempty
  have ns : G.neighborFinset x⊆S := by
    intro y hy
    have e := (G.mem_neighborFinset _ _).mp hy
    rcases sides.cover y with ya|yb|ys
    · rcases degree_pair (G:=G) x y e.ne with h|h
      · exact ((not_lt_of_ge h) (high x xa)).elim
      · exact ((not_lt_of_ge h) (high y ya)).elim
    · exact (sides.no_cross x xa y yb e).elim
    · exact ys
  have bound := card_le_card ns
  rw [G.card_neighborFinset_eq_degree] at bound
  have low := Graph189CutSides.connectivity_le_degree (G:=G) x
  exact ⟨x,xa,by omega⟩
theorem few_ports (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (sz : S.card=2) (point : ∀v,G.distEven v ≤ G.secondSmallestDegree+1)
    (shallow : ∀v∈A,G.secondSmallestDegree ≤ G.degree v → ∃i∈S,G.Adj i v)
    (highA : ∃x∈A,G.secondSmallestDegree ≤ G.degree x)
    (few : (A.filter (fun v => ∃i∈S,G.Adj i v)).card+2 ≤ G.secondSmallestDegree) :
    Fintype.card V≤3*G.secondSmallestDegree+1 := by
  classical
  let k := G.secondSmallestDegree
  let P (R : Finset V) := R.filter (fun v => ∃i∈S,G.Adj i v)
  change (P A).card+2 ≤ k at few
  obtain ⟨x,xa,xh⟩ := highA
  have offA : (A\P A).card≤1 := card_le_one.mpr (by
    intro a ha b hb
    by_contra ne
    rcases degree_pair (G:=G) a b ne with h|h
    · exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,shallow a (mem_sdiff.mp ha).1 h⟩)
    · exact (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨(mem_sdiff.mp hb).1,shallow b (mem_sdiff.mp hb).1 h⟩))
  have sizeA := card_sdiff_add_card_eq_card (show P A⊆A from filter_subset _ _)
  have cover : univ⊆(A∪B)∪S := by
    intro y _
    rcases sides.cover y with a|b|s
    · exact mem_union_left _ (mem_union_left _ a)
    · exact mem_union_left _ (mem_union_right _ b)
    · exact mem_union_right _ s
  have total := (card_le_card cover).trans (card_union_le _ _)
  rw [card_univ] at total
  have split := card_union_le A B
  have incl {a : V} (aa : a∈A) : insert a (G.neighborFinset a)⊆A∪S := by
    intro w hw
    rcases mem_insert.mp hw with same|wn
    · exact mem_union_left _ (same.symm ▸ aa)
    rcases sides.cover w with wa|wb|ws
    · exact mem_union_left _ wa
    · exact (sides.no_cross a aa w wb ((G.mem_neighborFinset _ _).mp wn)).elim
    · exact mem_union_right _ ws
  have nAS := card_union_of_disjoint sides.left_cut
  have xdeg := card_le_card (incl xa)
  rw [card_insert_of_notMem (by simp),G.card_neighborFinset_eq_degree,nAS] at xdeg
  change k ≤ G.degree x at xh
  have nonempty : (A\P A).Nonempty := card_pos.mp (by omega)
  obtain ⟨z,az⟩ := nonempty
  obtain ⟨za,np⟩ := mem_sdiff.mp az
  have nonport (i : V) (si : i∈S) : ¬G.Adj z i := fun e => np (mem_filter.mpr ⟨za,i,si,e.symm⟩)
  have xp : x∈P A := mem_filter.mpr ⟨xa,shallow x xa xh⟩
  have neq : x≠z := fun eq => np (eq ▸ xp)
  have equality : insert x (G.neighborFinset x)=A∪S := by
    apply eq_of_subset_of_card_le (incl xa)
    rw [card_insert_of_notMem (by simp),G.card_neighborFinset_eq_degree,nAS]
    omega
  have touch (w : V) (wa : w∈A∪S) (ne : w≠x) : G.Adj x w := by
    rw [←equality] at wa
    exact (G.mem_neighborFinset _ _).mp ((mem_insert.mp wa).resolve_left ne)
  have all (i : V) (si : i∈S) : G.Adj x i := touch i (mem_union_right _ si)
    (fun eq => Finset.disjoint_left.mp sides.left_cut xa (eq ▸ si))
  have xz := touch z (mem_union_left _ za) neq.symm
  have dis : Disjoint ({x,z}:Finset V) B := Finset.disjoint_left.mpr (fun a ha ab => by
    rcases (show a=x ∨ a=z by simpa using ha) with rfl|rfl
    · exact Finset.disjoint_left.mp sides.apart xa ab
    · exact Finset.disjoint_left.mp sides.apart za ab)
  have small := Graph189PortDifference.even_cover ({x,z}:Finset V) B k dis point (by
    intro w wb
    have eq := offset hc sides za xa xz.symm nonport all w wb
    by_cases he : Even (G.dist x w)
    · exact ⟨x,by simp,he⟩
    · exact ⟨z,by simp,by rw [Nat.even_iff] at he ⊢; omega⟩)
  rw [show ({x,z}:Finset V).card=2 by simp [neq]] at small
  change Fintype.card V≤3*k+1
  omega
end Graph189ShallowCommonOrder
end
-- Source module Graph189MixedDeepCounts
section
open Finset SimpleGraph Graph189DeepCommonPair
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189MixedDeepCounts
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {p q : V}
private def ports (G : SimpleGraph V) [DecidableRel G.Adj] (X S : Finset V) :=
  X.filter (fun y => ∃i∈S,G.Adj i y)
theorem nonports (hc : G.Connected) (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1)
    (sides : Graph189CutSides.CutSides G A B S) (sc : S.card ≤ G.vertexConnectivity)
    {x : V} (deep : Deep G A S x) : (B\ports G B S).card+S.card ≤ G.secondSmallestDegree+1 := by
  classical
  let R := B\ports G B S
  let H := R.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
  have support : Graph189PortLabels.support G S x=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨si,xi⟩ := mem_filter.mp hi
    exact deep.2.2 i si xi.symm
  have cover : H.filter (fun y => Even (G.dist x y))=H := filter_eq_self.mpr (by
    intro y hh
    obtain ⟨yr,hy⟩ := mem_filter.mp hh
    have low : Deep G B S y := ⟨(mem_sdiff.mp yr).1,hy,fun i si iy =>
      (mem_sdiff.mp yr).2 (mem_filter.mpr ⟨(mem_sdiff.mp yr).1,i,si,iy⟩)⟩
    obtain ⟨_,_,_,_,four⟩ := nearest hc sides cap deep low
    rw [four]; decide)
  have bd := Graph189BoundaryDebit.even_quota hc sides (fun T h =>
    Graph189CutSides.connected_after_smaller_deletion (G:=G) T (h.trans_le sc)) cap
    (show H⊆B from (filter_subset _ _).trans sdiff_subset) deep.1
  rw [cover,support,card_empty,Nat.add_zero] at bd
  have few : (R\H).card≤1 := by
    apply card_le_one.mpr
    intro u hu v hv
    by_contra diff
    exact (degree_pair (G:=G) u v diff).elim
      (fun high => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,high⟩))
      (fun high => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,high⟩))
  have pop := card_sdiff_add_card_eq_card (show H⊆R from filter_subset _ _)
  change R.card+S.card ≤ G.secondSmallestDegree+1
  omega
theorem opposite (hc : G.Connected) (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1)
    (sides : Graph189CutSides.CutSides G A B S) (sc : S.card ≤ G.vertexConnectivity)
    (sz : S.card=2) {y z : V} (deep : Deep G B S y) (zb : z∈B) (common : ∀i∈S,G.Adj z i) :
    A.card+1≤2*G.secondSmallestDegree := by
  classical
  have debit := nonports hc cap sides.swap sc deep
  rw [sz] at debit
  have quota := port_bound hc sides.swap cap zb common
  change (ports G A S).card ≤ G.secondSmallestDegree at quota
  have total := card_sdiff_add_card_eq_card (show ports G A S⊆A from filter_subset _ _)
  omega
end Graph189MixedDeepCounts
end
-- Source module Graph189PositiveEvenCut
section
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189PositiveEvenCut
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
noncomputable def evenOthers (G : SimpleGraph V) (x : V) : Finset V := by
  classical
  exact (univ.filter (fun y => Even (G.dist x y))).erase x
theorem mem_even_others {x y : V} (ne : y≠x) (parity : Even (G.dist x y)) :
    y∈evenOthers G x := by
  classical
  exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,parity⟩⟩
theorem even_others_card {x : V} {k : ℕ} (cap : G.distEven x ≤ k+1) : (evenOthers G x).card ≤ k := by
  classical
  have self : x∈univ.filter (fun y => Even (G.dist x y)) := by simp
  change ((univ.filter (fun y => Even (G.dist x y))).erase x).card ≤ k
  rw [card_erase_of_mem self]
  change (univ.filter (fun y => Even (G.dist x y))).card ≤ k+1 at cap
  omega
theorem high_distance_four [Nontrivial V] [DecidableRel G.Adj] (hc : G.Connected)
    (cap : ∀v,G.distEven v≤1+G.secondSmallestDegree) {x y : V}
    (hx : G.secondSmallestDegree ≤ G.degree x) (hy : G.secondSmallestDegree ≤ G.degree y) :
    G.dist x y≤4 := by
  have bd := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u:=x) (v:=y)).trans
    (diameter_le_five hc cap)
  by_contra! far
  have eq : G.dist x y=5 := by omega
  rcases five_endpoints hc (fun v => by simpa only [Nat.add_comm 1] using cap v) x y eq with l|l <;> omega
end Graph189PositiveEvenCut
end
-- Source module Graph189TwoCutRecut
section
namespace Graph189TwoCutRecut
open Finset SimpleGraph Graph189PositiveEvenCut
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj] in
private theorem two (hc : G.Connected) {x a y : V} (ne : x≠y)
    (no : ¬G.Adj x y) (xa : G.Adj x a) (ay : G.Adj a y) : G.dist x y=2 := by
  have lo := (hc x y).one_lt_dist_of_ne_of_not_adj ne no
  have hi := G.dist_le (Walk.cons xa (.cons ay .nil))
  change G.dist x y≤2 at hi
  omega
omit [Nontrivial V] [DecidableRel G.Adj] in
private theorem two_mem (hc : G.Connected) {x a y : V} (ne : x≠y)
    (no : ¬G.Adj x y) (xa : G.Adj x a) (ay : G.Adj a y) : y∈evenOthers G x :=
  mem_even_others ne.symm (by rw [two hc ne no xa ay]; exact ⟨1,rfl⟩)
variable {A B U W : Finset V} {p q g : V}
omit [Fintype V] [Nontrivial V] [DecidableRel G.Adj] in
theorem opposite_arm_distances (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B {p,q})
    (split : B=insert g (U∪W)) (ud : Disjoint U W) (gU : g∉U)
    (noCross : ∀ u∈U, ∀ w∈W, ¬G.Adj u w)
    (uq : ∀ u∈U, ¬G.Adj u q) (wp : ∀ w∈W, ¬G.Adj w p) (pq : ¬G.Adj p q)
    {f x : V} (fw : f∈W) (xu : x∈U) (gx : ¬G.Adj g x) :
    3 ≤ G.dist f x ∧ (G.dist f x=3 → G.dist g x=2) := by
  classical
  have Ub : U⊆B := by intro u hu; rw [split]; exact mem_insert_of_mem (mem_union_left W hu)
  have Wb : W⊆B := by intro w hw; rw [split]; exact mem_insert_of_mem (mem_union_right U hw)
  have xd : ∀ {t}, G.Adj t x → t∈U ∨ t=p := by
    intro t edge
    rcases sides.cover t with ta|tb|ts
    · exact (sides.no_cross t ta x (Ub xu) edge).elim
    · rw [split] at tb
      rcases mem_insert.mp tb with rfl|tm
      · exact (gx edge).elim
      rcases mem_union.mp tm with tu|tw
      · exact Or.inl tu
      · exact (noCross x xu t tw edge.symm).elim
    · rcases (show t=p ∨ t=q by simpa using ts) with rfl|rfl
      · exact Or.inr rfl
      · exact (uq x xu edge.symm).elim
  have fd : ∀ {t}, G.Adj f t → t=g ∨ t∈W ∨ t=q := by
    intro t edge
    rcases sides.cover t with ta|tb|ts
    · exact (sides.no_cross t ta f (Wb fw) edge.symm).elim
    · rw [split] at tb
      rcases mem_insert.mp tb with rfl|tm
      · exact Or.inl rfl
      rcases mem_union.mp tm with tu|tw
      · exact (noCross t tu f fw edge.symm).elim
      · exact Or.inr (Or.inl tw)
    · rcases (show t=p ∨ t=q by simpa using ts) with rfl|rfl
      · exact (wp f fw edge).elim
      · exact Or.inr (Or.inr rfl)
  have ne : f≠x := fun eq => disjoint_left.mp ud xu (eq ▸ fw)
  have non : ¬G.Adj f x := fun e => noCross x xu f fw e.symm
  have twoLower := (hc f x).one_lt_dist_of_ne_of_not_adj ne non
  have wlen : ∃ P : G.Walk f x, P.length=G.dist f x := (hc f x).exists_walk_length_eq_dist
  constructor
  · by_contra! short
    obtain ⟨P,lp⟩ := wlen
    have len : P.length=2 := by omega
    have first : G.Adj f (P.getVert 1) := by
      simpa using P.adj_getVert_succ (show 0 < P.length by omega)
    have tail : G.Adj (P.getVert 1) x := by
      have eq : P.getVert 2=x := by rw [←len,P.getVert_length]
      simpa only [eq] using P.adj_getVert_succ (show 1 < P.length by omega)
    rcases xd tail with hu|hp
    · exact noCross _ hu f fw first.symm
    · exact wp f fw (hp ▸ first)
  · intro exactThree
    obtain ⟨P,lp⟩ := wlen
    have len : P.length=3 := lp.trans exactThree
    have first : G.Adj f (P.getVert 1) := by
      simpa using P.adj_getVert_succ (show 0 < P.length by omega)
    have mid : G.Adj (P.getVert 1) (P.getVert 2) := by
      exact P.adj_getVert_succ (show 1 < P.length by omega)
    have tail : G.Adj (P.getVert 2) x := by
      have eq : P.getVert 3=x := by rw [←len,P.getVert_length]
      simpa only [eq] using P.adj_getVert_succ (show 2 < P.length by omega)
    have hit : P.getVert 1=g := by
      rcases fd first with ha|hw|hq
      · exact ha
      · rcases xd tail with hu|hp
        · exact (noCross _ hu _ hw mid.symm).elim
        · exact (wp _ hw (hp ▸ mid)).elim
      · rcases xd tail with hu|hp
        · exact (uq _ hu (hq ▸ mid.symm)).elim
        · exact (pq (by simpa only [hq,hp] using mid.symm)).elim
    exact two hc (fun eq => gU (eq.symm ▸ xu)) gx (hit ▸ mid) tail
theorem final_bound (hc : G.Connected) (cap : ∀ v, G.distEven v≤1+G.secondSmallestDegree)
    (sides : Graph189CutSides.CutSides G A B {p,q}) (split : B=insert g (U∪W))
    (ud : Disjoint U W) (gU : g∉U)
    (noCross : ∀ u∈U, ∀ w∈W, ¬G.Adj u w)
    (uq : ∀ u∈U, ¬G.Adj u q) (wp : ∀ w∈W, ¬G.Adj w p) (pq : ¬G.Adj p q)
    (aCommon : ∀ a∈A, G.secondSmallestDegree ≤ G.degree a → G.Adj a q)
    {f : V} (fw : f∈W) (fq : G.Adj f q) (fg : G.Adj f g)
    (highf : G.secondSmallestDegree ≤ G.degree f)
    (wbound : (W.filter (fun x => G.secondSmallestDegree ≤ G.degree x)).card +
      (if G.Adj g q then 1 else 0) + 1 ≤ G.secondSmallestDegree) :
    Fintype.card V≤3*G.secondSmallestDegree+2 := by
  classical
  let k := G.secondSmallestDegree
  let Ah := A.filter (fun x => k ≤ G.degree x)
  let Uh := U.filter (fun x => k ≤ G.degree x)
  let Wh := W.filter (fun x => k ≤ G.degree x)
  let L := univ.filter (fun x => G.degree x < k)
  let T := Uh.filter (fun x => G.Adj g x ∨ G.dist f x=4)
  let R := Uh \ T
  have Ub : U⊆B := by intro u hu; rw [split]; exact mem_insert_of_mem (mem_union_left W hu)
  have Wb : W⊆B := by intro w hw; rw [split]; exact mem_insert_of_mem (mem_union_right U hw)
  have gb : g∈B := by rw [split]; exact mem_insert_self _ _
  have qs : q∈({p,q}:Finset V) := by simp
  have qB : q∉B := fun h => disjoint_left.mp sides.right_cut h qs
  have fA : Ah⊆evenOthers G f := by
    intro a ha
    obtain ⟨aa,ah⟩ := mem_filter.mp ha
    exact two_mem hc (fun eq => disjoint_left.mp sides.apart (eq.symm ▸ aa) (Wb fw))
      (fun e => sides.no_cross a aa f (Wb fw) e.symm) fq (aCommon a aa ah).symm
  have fT : T⊆evenOthers G f := by
    intro x hx
    obtain ⟨hu,edge|far⟩ := mem_filter.mp hx
    · have xu := (mem_filter.mp hu).1
      exact two_mem hc (fun eq => disjoint_left.mp ud (eq.symm ▸ xu) fw)
        (fun e => noCross x xu f fw e.symm) fg edge
    · exact mem_even_others (by rintro rfl; simp at far) (by rw [far]; exact ⟨2,rfl⟩)
  have dis : Disjoint Ah T := by
    apply Finset.disjoint_left.mpr
    intro x ha ht
    exact disjoint_left.mp sides.apart (mem_filter.mp ha).1
      (Ub (mem_filter.mp (mem_filter.mp ht).1).1)
  have fbound := (card_le_card (union_subset fA fT)).trans
    (even_others_card (by simpa only [Nat.add_comm 1] using cap f))
  rw [card_union_of_disjoint dis] at fbound
  have gR : R⊆evenOthers G g := by
    intro x hx
    obtain ⟨hu,nt⟩ := mem_sdiff.mp hx
    obtain ⟨xu,xh⟩ := mem_filter.mp hu
    have gx : ¬G.Adj g x := fun e => nt (mem_filter.mpr ⟨hu,Or.inl e⟩)
    have noFour : G.dist f x≠4 := fun e => nt (mem_filter.mpr ⟨hu,Or.inr e⟩)
    obtain ⟨lo,lift⟩ := opposite_arm_distances hc sides split ud gU noCross uq wp pq fw xu gx
    have hi := high_distance_four hc cap highf xh
    have eq := lift (by omega)
    exact mem_even_others (by rintro rfl; simp at eq) (by rw [eq]; exact ⟨1,rfl⟩)
  have gRow : (evenOthers G g).card ≤ k :=
    even_others_card (by simpa only [Nat.add_comm 1] using cap g)
  have gbound : R.card + (if G.Adj g q then 0 else 1) ≤ k := by
    split
    · exact (by simpa using (card_le_card gR).trans gRow)
    · rename_i non
      have gqne : g≠q := fun eq => qB (eq ▸ gb)
      have qEven := two_mem hc gqne non fg.symm fq
      have outside : q∉R := fun h => qB (Ub (mem_filter.mp (mem_sdiff.mp h).1).1)
      have sub : insert q R⊆evenOthers G g := by
        intro v hv
        rcases mem_insert.mp hv with rfl|hr
        · exact qEven
        · exact gR hr
      have le := (card_le_card sub).trans gRow
      rw [card_insert_of_notMem outside] at le
      exact le
  have part : R.card+T.card=Uh.card := by
    have sub : T⊆Uh := filter_subset _ _
    simpa only [inter_eq_right.mpr sub] using card_sdiff_add_card_inter Uh T
  have sum : Ah.card+Uh.card+Wh.card≤3*k-2 := by
    change Ah.card+T.card ≤ k at fbound
    change Wh.card+(if G.Adj g q then 1 else 0)+1 ≤ k at wbound
    by_cases edge : G.Adj g q <;> simp only [edge,if_true,if_false] at gbound wbound <;> omega
  have low : L.card≤1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra ne
    obtain high|high := degree_pair (G:=G) x y ne
    · exact (not_lt_of_ge high) (mem_filter.mp hx).2
    · exact (not_lt_of_ge high) (mem_filter.mp hy).2
  have cover : (univ : Finset V)⊆((((Ah∪Uh)∪Wh)∪{p,q})∪{g})∪L := by
    intro v _
    by_cases ht : k ≤ G.degree v
    · apply mem_union_left
      rcases sides.cover v with va|vb|vs
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨va,ht⟩))))
      · rw [split] at vb
        rcases mem_insert.mp vb with rfl|vm
        · exact mem_union_right _ (mem_singleton_self _)
        rcases mem_union.mp vm with vu|vw
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨vu,ht⟩))))
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨vw,ht⟩)))
      · exact mem_union_left _ (mem_union_right _ vs)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,Nat.lt_of_not_ge ht⟩)
  have bound := card_le_card cover
  rw [card_univ] at bound
  have pA := card_union_le Ah Uh
  have pB := card_union_le (Ah∪Uh) Wh
  have pS := card_union_le ((Ah∪Uh)∪Wh) ({p,q}:Finset V)
  have pG := card_union_le (((Ah∪Uh)∪Wh)∪({p,q}:Finset V)) ({g}:Finset V)
  have pL := card_union_le ((((Ah∪Uh)∪Wh)∪({p,q}:Finset V))∪({g}:Finset V)) L
  have ps : ({p,q}:Finset V).card≤2 := (card_insert_le p {q}).trans (by simp)
  have gs : ({g}:Finset V).card=1 := by simp
  change Fintype.card V≤3*k+2
  omega
omit [Nontrivial V] in
theorem gate_arm_row (hc : G.Connected) (cap : ∀ v, G.distEven v≤1+G.secondSmallestDegree)
    (sides : Graph189CutSides.CutSides G A B {p,q}) (split : B=insert g (U∪W))
    (different : p≠q) (ud : Disjoint U W) (noCross : ∀ u∈U, ∀ w∈W, ¬G.Adj u w)
    (uq : ∀ u∈U, ¬G.Adj u q)
    (contacts : (A.filter (G.Adj p)).card+1=G.secondSmallestDegree)
    (many : 2≤(W.filter (G.Adj g)).card)
    {y u : V} (yu : G.Adj y u) (uc : u∈U) (yp : G.Adj y p) (ug : G.Adj u g) :
    (W.filter (G.Adj g)).card+(if G.Adj g q then 1 else 0)+1 ≤ G.secondSmallestDegree := by
  classical
  let k := G.secondSmallestDegree
  let D := W.filter (G.Adj g)
  let P := A.filter (G.Adj p)
  have Ub : U⊆B := by intro u hu; rw [split]; exact mem_insert_of_mem (mem_union_left W hu)
  have Wb : W⊆B := by intro w hw; rw [split]; exact mem_insert_of_mem (mem_union_right U hw)
  have ps : p∈({p,q}:Finset V) := by simp
  have qs : q∈({p,q}:Finset V) := by simp
  have pB : p∉B := fun hp => disjoint_left.mp sides.right_cut hp ps
  have qB : q∉B := fun hq => disjoint_left.mp sides.right_cut hq qs
  have cap' : (evenOthers G u).card ≤ k :=
    even_others_card (by simpa only [Nat.add_comm 1] using cap u)
  have row : D⊆evenOthers G u := by
    intro w dw
    obtain ⟨ww,gw⟩ := mem_filter.mp dw
    exact two_mem hc (fun eq => disjoint_left.mp ud uc (eq.symm ▸ ww))
      (noCross u uc w ww) ug gw
  have up : ¬G.Adj u p := by
    intro edge
    have other : P⊆evenOthers G u := by
      intro a ap
      obtain ⟨aa,ha⟩ := mem_filter.mp ap
      exact two_mem hc (fun eq => disjoint_left.mp sides.apart aa (eq ▸ Ub uc))
        (fun e => sides.no_cross a aa u (Ub uc) e.symm) edge ha
    have separate : Disjoint P D := by
      apply Finset.disjoint_left.mpr
      intro v hv hd
      exact disjoint_left.mp sides.apart (mem_filter.mp hv).1 (Wb (mem_filter.mp hd).1)
    have count := (card_le_card (union_subset other row)).trans cap'
    rw [card_union_of_disjoint separate] at count
    change P.card+1=k at contacts
    change 2 ≤ D.card at many
    omega
  have pe : p∈evenOthers G u :=
    two_mem hc (fun eq => pB (eq ▸ Ub uc)) up yu.symm yp
  have addP : insert p D⊆evenOthers G u := by
    intro v hv
    rcases mem_insert.mp hv with rfl|hd
    · exact pe
    · exact row hd
  have np : p∉D := fun h => pB (Wb (mem_filter.mp h).1)
  change D.card+(if G.Adj g q then 1 else 0)+1 ≤ k
  by_cases gq : G.Adj g q
  · have qe : q∈evenOthers G u :=
      two_mem hc (fun eq => qB (eq ▸ Ub uc)) (uq u uc) ug gq
    have more : insert q (insert p D)⊆evenOthers G u := by
      intro v hv
      rcases mem_insert.mp hv with rfl|hp
      · exact qe
      · exact addP hp
    have nq : q∉insert p D := by
      intro h
      rcases mem_insert.mp h with eq|hd
      · exact different eq.symm
      · exact qB (Wb (mem_filter.mp hd).1)
    have count := (card_le_card more).trans cap'
    rw [card_insert_of_notMem nq,card_insert_of_notMem np] at count
    simpa only [if_pos gq] using count
  · have count := (card_le_card addP).trans cap'
    rw [card_insert_of_notMem np] at count
    simpa only [if_neg gq,add_zero] using count
theorem exists_high_q_contact (sides : Graph189CutSides.CutSides G A B {p,q})
    (split : B=insert g (U∪W))
    (noCross : ∀ u∈U, ∀ w∈W, ¬G.Adj u w) (wp : ∀ w∈W, ¬G.Adj w p)
    (hasTriangle : ∀ u v, G.Adj u v → ∃ t, G.Adj u t ∧ G.Adj v t)
    (highGate : ∀ w∈W, G.secondSmallestDegree ≤ G.degree w → G.Adj g w)
    (many : G.secondSmallestDegree≤(W.filter (fun w => G.secondSmallestDegree ≤ G.degree w)).card+2)
    (wbound : (W.filter (G.Adj g)).card+(if G.Adj g q then 1 else 0)+1 ≤ G.secondSmallestDegree)
    (contact : ∃ w∈W, G.Adj w q) :
    ∃ f∈W, G.Adj f q ∧ G.secondSmallestDegree ≤ G.degree f := by
  classical
  let k := G.secondSmallestDegree
  let H := W.filter (fun w => k ≤ G.degree w)
  let D := W.filter (G.Adj g)
  have Wb : W⊆B := by intro w hw; rw [split]; exact mem_insert_of_mem (mem_union_right U hw)
  obtain ⟨z,zw,zq⟩ := contact
  by_cases high : k ≤ G.degree z
  · exact ⟨z,zw,zq,high⟩
  obtain ⟨t,qt,zt⟩ := hasTriangle q z zq.symm
  have gateImpossible (gq : G.Adj g q) (gz : G.Adj g z) : False := by
    have absent : z∉H := fun h => high (mem_filter.mp h).2
    have sub : insert z H⊆D := by
      intro v hv
      rcases mem_insert.mp hv with rfl|hh
      · exact mem_filter.mpr ⟨zw,gz⟩
      · obtain ⟨vw,vh⟩ := mem_filter.mp hh
        exact mem_filter.mpr ⟨vw,highGate v vw vh⟩
    have count := card_le_card sub
    rw [card_insert_of_notMem absent] at count
    change D.card + (if G.Adj g q then 1 else 0) + 1 ≤ k at wbound
    rw [if_pos gq] at wbound
    change k ≤ H.card+2 at many
    omega
  rcases sides.cover t with ta|tb|ts
  · exact (sides.no_cross t ta z (Wb zw) zt.symm).elim
  · rw [split] at tb
    rcases mem_insert.mp tb with rfl|tm
    · exact (gateImpossible qt.symm zt.symm).elim
    rcases mem_union.mp tm with tu|tw
    · exact (noCross t tu z zw zt.symm).elim
    · exact ⟨t,tw,qt.symm,(degree_pair (G:=G) z t zt.ne).resolve_left high⟩
  · rcases (show t=p ∨ t=q by simpa using ts) with rfl|rfl
    · exact (wp z zw zt).elim
    · exact (G.loopless.irrefl _ qt).elim
end Graph189TwoCutRecut
end
-- Source module Graph189TwoCutLayout
section
namespace Graph189TwoCutLayout
open Finset SimpleGraph Graph189PositiveEvenCut
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B : Finset V} {p q y : V}
omit [Nontrivial V] [DecidableRel G.Adj] in
private theorem two_mem (hc : G.Connected) {x a z : V} (ne : x≠z)
    (no : ¬G.Adj x z) (xa : G.Adj x a) (az : G.Adj a z) : z∈evenOthers G x := by
  have lo := (hc x z).one_lt_dist_of_ne_of_not_adj ne no
  have hi := G.dist_le (Walk.cons xa (.cons az .nil))
  change G.dist x z≤2 at hi
  exact mem_even_others ne.symm (by rw [show G.dist x z=2 by omega]; exact ⟨1,rfl⟩)
structure Layout (G : SimpleGraph V) (A B : Finset V) (p y : V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] where
  U : Finset V
  W : Finset V
  gate : V
  near : V
  split : B=insert gate (U∪W)
  apart : Disjoint U W
  gateU : gate∉U
  gateW : gate∉W
  wNonempty : W.Nonempty
  yU : y∈U
  nearU : near∈U
  yNear : G.Adj y near
  nearGate : G.Adj near gate
  noCross : ∀ u∈U, ∀ w∈W, ¬G.Adj u w
  noP : ∀ w∈W, ¬G.Adj w p
  center : ∀ u∈U, u=y ∨ G.Adj y u
  row : evenOthers G y=insert gate (A.filter (G.Adj p))
omit [Nontrivial V] in
theorem contact_bound (hc : G.Connected) (cap : ∀ v, G.distEven v≤1+G.secondSmallestDegree)
    (sides : Graph189CutSides.CutSides G A B {p,q}) (ya : y∈A) (yp : G.Adj y p) :
    (B.filter (G.Adj p)).card ≤ G.secondSmallestDegree := by
  apply (card_le_card ?_).trans (even_others_card (by simpa only [Nat.add_comm 1] using cap y))
  intro v hv
  obtain ⟨vb,vp⟩ := mem_filter.mp hv
  exact two_mem hc (fun eq => disjoint_left.mp sides.apart (eq ▸ ya) vb)
    (sides.no_cross y ya v vb) yp vp
omit [Nontrivial V] in
theorem closed_bound (hc : G.Connected) (cap : ∀ v, G.distEven v≤1+G.secondSmallestDegree)
    (sides : Graph189CutSides.CutSides G A B {p,q}) (yp : G.Adj y p)
    (bPorts : (B.filter (G.Adj p)).card ≤ G.secondSmallestDegree)
    (g : V) (cover : ∀ v∈B, v=g ∨ v=y ∨ G.Adj y v) :
    B.card≤2*G.secondSmallestDegree+1 := by
  classical
  let K := B.filter (G.Adj p)
  let L := evenOthers G p
  have ps : p∈({p,q}:Finset V) := by simp
  have cnt : B⊆insert g (K∪L) := by
    intro v vb
    by_cases pv : G.Adj p v
    · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨vb,pv⟩))
    rcases cover v vb with rfl|rfl|yv
    · exact mem_insert_self _ _
    · exact (pv yp.symm).elim
    · have pvne : p≠v := fun h => disjoint_left.mp sides.right_cut vb (h ▸ ps)
      exact mem_insert_of_mem (mem_union_right _ (two_mem hc pvne pv yp.symm yv))
  have first := (card_le_card cnt).trans (card_insert_le _ _)
  have pair := card_union_le K L
  have even : L.card ≤ G.secondSmallestDegree :=
    even_others_card (by simpa only [Nat.add_comm 1] using cap p)
  change K.card ≤ G.secondSmallestDegree at bPorts
  omega
omit [Nontrivial V] in
theorem build (hc : G.Connected) (cap : ∀ v, G.distEven v≤1+G.secondSmallestDegree)
    (sides : Graph189CutSides.CutSides G A B {p,q})
    (connected : (G.induce (B:Set V)).Connected)
    (yb : y∈B) (yp : G.Adj y p)
    (contacts : (A.filter (G.Adj p)).card+1=G.secondSmallestDegree)
    (bPorts : (B.filter (G.Adj p)).card ≤ G.secondSmallestDegree)
    (large : 2*G.secondSmallestDegree+1 < B.card) :
    Nonempty (Layout G A B p y) := by
  classical
  let U := B.filter (fun v => v=y ∨ G.Adj y v)
  let P := A.filter (G.Adj p)
  obtain ⟨x,xb,notY,notAdj⟩ : ∃ x∈B, x≠y ∧ ¬G.Adj y x := by
    by_contra none
    exact (not_le_of_gt large) (closed_bound hc cap sides yp bPorts y
      (fun v vb => Or.inr (by
        by_cases eq : v=y
        · exact Or.inl eq
        by_cases edge : G.Adj y v
        · exact Or.inr edge
        · exact (none ⟨v,vb,eq,edge⟩).elim)))
  obtain ⟨path⟩ := connected (⟨y,yb⟩ : (B : Set V)) ⟨x,xb⟩
  obtain ⟨u,w,uNear,wFar,uw,_⟩ := Graph189CutSides.walk_exits
    (G:=G.induce (B:Set V)) (fun v => v.val=y ∨ G.Adj y v.val) path
    (Or.inl rfl) (not_or.mpr ⟨notY,notAdj⟩)
  let g := w.val
  have gb : g∈B := w.property
  have ug : G.Adj u.val g := uw
  have yg : ¬G.Adj y g := (not_or.mp wFar).2
  have gne : y≠g := fun eq => (not_or.mp wFar).1 eq.symm
  have yu : G.Adj y u.val := uNear.elim (fun eq => False.elim (yg (eq ▸ ug))) id
  have gU : g∉U := fun h => wFar (mem_filter.mp h).2
  let W := B \ insert g U
  have gW : g∉W := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
  have split : B=insert g (U∪W) := by
    ext v
    constructor
    · intro vb
      by_cases eq : v=g
      · exact mem_insert.mpr (Or.inl eq)
      by_cases hu : v∈U
      · exact mem_insert_of_mem (mem_union_left _ hu)
      · exact mem_insert_of_mem (mem_union_right _
          (mem_sdiff.mpr ⟨vb,fun h => (mem_insert.mp h).elim eq hu⟩))
    · intro hv
      rcases mem_insert.mp hv with rfl|hv
      · exact gb
      rcases mem_union.mp hv with hu|hw
      · exact (mem_filter.mp hu).1
      · exact (mem_sdiff.mp hw).1
  have nonempty : W.Nonempty := by
    by_contra bad
    have empty := not_nonempty_iff_eq_empty.mp bad
    have bound := closed_bound hc cap sides yp bPorts g (by
      intro v vb
      have vg : v∈insert g U := by simpa only [split,empty,union_empty] using vb
      rcases mem_insert.mp vg with eq|hu
      · exact Or.inl eq
      · exact Or.inr (mem_filter.mp hu).2)
    exact (not_le_of_gt large) bound
  have ga : g∉P := fun h => disjoint_left.mp sides.apart (mem_filter.mp h).1 gb
  have row : evenOthers G y=insert g P := by
    have sub : insert g P⊆evenOthers G y := by
      intro v hv
      rcases mem_insert.mp hv with rfl|hp
      · exact two_mem hc gne yg yu ug
      obtain ⟨va,vp⟩ := mem_filter.mp hp
      exact two_mem hc (fun eq => disjoint_left.mp sides.apart va (eq ▸ yb))
        (fun e => sides.no_cross v va y yb e.symm) yp vp
    have size := even_others_card (by simpa only [Nat.add_comm 1] using cap y)
    have count := card_insert_of_notMem ga
    change P.card+1=G.secondSmallestDegree at contacts
    exact (eq_of_subset_of_card_le sub (by omega)).symm
  have noW (v : V) (vw : v∈W) : v∉evenOthers G y := by
    rw [row]
    intro h
    rcases mem_insert.mp h with vg|vp
    · exact gW (vg ▸ vw)
    · exact disjoint_left.mp sides.apart (mem_filter.mp vp).1 (mem_sdiff.mp vw).1
  have miss (v : V) (vw : v∈W) : y≠v ∧ ¬G.Adj y v := by
    have noU : v∉U := fun h => (mem_sdiff.mp vw).2 (mem_insert_of_mem h)
    have out : ¬(v=y ∨ G.Adj y v) :=
      fun h => noU (mem_filter.mpr ⟨(mem_sdiff.mp vw).1,h⟩)
    exact ⟨fun eq => (not_or.mp out).1 eq.symm,(not_or.mp out).2⟩
  refine ⟨⟨U,W,g,u.val,split,?_,gU,gW,nonempty,mem_filter.mpr ⟨yb,Or.inl rfl⟩,
    mem_filter.mpr ⟨u.property,uNear⟩,yu,ug,?_,?_,?_,row⟩⟩
  · apply Finset.disjoint_left.mpr
    intro a hu hw
    exact (mem_sdiff.mp hw).2 (mem_insert_of_mem hu)
  · intro a au b bw ab
    rcases (mem_filter.mp au).2 with rfl|ya
    · exact (miss b bw).2 ab
    · exact noW b bw (two_mem hc (miss b bw).1 (miss b bw).2 ya ab)
  · intro b bw bp
    exact noW b bw (two_mem hc (miss b bw).1 (miss b bw).2 yp bp.symm)
  · exact fun v hv => (mem_filter.mp hv).2
namespace Layout
variable (L : Layout G A B p y)
omit [Nontrivial V] in
theorem uSub : L.U⊆B := by
  intro u hu
  rw [L.split]
  exact mem_insert_of_mem (mem_union_left _ hu)
omit [Nontrivial V] in
theorem wSub : L.W⊆B := by
  intro w hw
  rw [L.split]
  exact mem_insert_of_mem (mem_union_right _ hw)
omit [Nontrivial V] in
theorem gate_mem : L.gate∈B :=
  (congrArg (fun D : Finset V => L.gate∈D) L.split).mpr (mem_insert_self _ _)
omit [Nontrivial V] in
theorem recut (sides : Graph189CutSides.CutSides G A B {p,q}) (diff : p≠q) :
    Graph189CutSides.CutSides G L.W (insert p (A∪L.U)) {q,L.gate} := by
  classical
  have ps : p∈({p,q}:Finset V) := by simp
  have qs : q∈({p,q}:Finset V) := by simp
  have pb : p∉B := fun hp => disjoint_left.mp sides.right_cut hp ps
  have qb : q∉B := fun hq => disjoint_left.mp sides.right_cut hq qs
  refine ⟨L.wNonempty,⟨p,mem_insert_self _ _⟩,?_,?_,?_,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro v hw hr
    rcases mem_insert.mp hr with rfl|hr
    · exact pb (L.wSub hw)
    rcases mem_union.mp hr with ha|hu
    · exact disjoint_left.mp sides.apart ha (L.wSub hw)
    · exact disjoint_left.mp L.apart hu hw
  · apply Finset.disjoint_left.mpr
    intro v hw ht
    rcases (show v=q ∨ v=L.gate by simpa using ht) with rfl|rfl
    · exact qb (L.wSub hw)
    · exact L.gateW hw
  · apply Finset.disjoint_left.mpr
    intro v hr ht
    rcases (show v=q ∨ v=L.gate by simpa using ht) with hq|hg
    · subst v
      rcases mem_insert.mp hr with eq|hr
      · exact diff eq.symm
      rcases mem_union.mp hr with ha|hu
      · exact disjoint_left.mp sides.left_cut ha qs
      · exact qb (L.uSub hu)
    · subst v
      rcases mem_insert.mp hr with eq|hr
      · exact pb (eq ▸ L.gate_mem)
      rcases mem_union.mp hr with ha|hu
      · exact disjoint_left.mp sides.apart ha L.gate_mem
      · exact L.gateU hu
  · intro v
    rcases sides.cover v with va|vb|vs
    · exact Or.inr (Or.inl (mem_insert_of_mem (mem_union_left _ va)))
    · rw [L.split] at vb
      rcases mem_insert.mp vb with rfl|vb
      · exact Or.inr (Or.inr (by simp))
      rcases mem_union.mp vb with vu|vw
      · exact Or.inr (Or.inl (mem_insert_of_mem (mem_union_right _ vu)))
      · exact Or.inl vw
    · rcases (show v=p ∨ v=q by simpa using vs) with rfl|rfl
      · exact Or.inr (Or.inl (mem_insert_self _ _))
      · exact Or.inr (Or.inr (by simp))
  · intro w hw v hv edge
    rcases mem_insert.mp hv with rfl|hv
    · exact L.noP w hw edge
    rcases mem_union.mp hv with va|vu
    · exact sides.no_cross v va w (L.wSub hw) edge.symm
    · exact L.noCross v vu w hw edge.symm
include L
omit [Nontrivial V] in
theorem qOut (sides : Graph189CutSides.CutSides G A B {p,q}) : q∉evenOthers G y := by
  classical
  have qs : q∈({p,q}:Finset V) := by simp
  rw [L.row]
  intro h
  rcases mem_insert.mp h with eq|qa
  · exact disjoint_left.mp sides.right_cut (eq.symm ▸ L.gate_mem) qs
  · exact disjoint_left.mp sides.left_cut (mem_filter.mp qa).1 qs
omit [Nontrivial V] in
theorem wOut (sides : Graph189CutSides.CutSides G A B {p,q}) {w : V} (hw : w∈L.W) :
    w∉evenOthers G y := by
  rw [L.row]
  intro h
  rcases mem_insert.mp h with eq|ha
  · exact L.gateW (eq ▸ hw)
  · exact disjoint_left.mp sides.apart (mem_filter.mp ha).1 (L.wSub hw)
omit [Nontrivial V] in
theorem q_contact (sides : Graph189CutSides.CutSides G A B {p,q}) (diff : p≠q)
    (smaller : ∀ T : Finset V, T.card<2 → (G.induce {v : V | v∉T}).Connected) :
    ∃ f∈L.W, G.Adj f q := by
  have qs : q∈({p,q}:Finset V) := by simp
  have ng : q≠L.gate := fun e =>
    disjoint_left.mp sides.right_cut (e.symm ▸ L.gate_mem) qs
  have size : ({q,L.gate}:Finset V).card=2 := by simp [ng]
  have small : ∀ T : Finset V, T.card<({q,L.gate}:Finset V).card →
      (G.induce {v : V | v∉T}).Connected := by simpa only [size] using smaller
  exact ((L.recut sides diff).contacts_of_minimum small (by simp)).1
omit [Nontrivial V] in
theorem private_y (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B {p,q})
    (diff : p≠q) (yp : G.Adj y p)
    (smaller : ∀ T : Finset V, T.card<2 → (G.induce {v : V | v∉T}).Connected) :
    ¬G.Adj y q := by
  intro yq
  obtain ⟨f,fw,fq⟩ := L.q_contact sides diff smaller
  have fy : y≠f := by
    intro e
    exact L.noP f fw (e ▸ yp)
  have no := L.noCross y L.yU f fw
  exact L.wOut sides fw (two_mem hc fy no yq fq.symm)
end Layout
end Graph189TwoCutLayout
end
-- Source module Graph189TwoCutShallow
section
namespace Graph189TwoCutShallow
open Finset SimpleGraph Graph189PositiveEvenCut Graph189TwoCutLayout
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B : Finset V} {p q y : V}
omit [Nontrivial V] [DecidableRel G.Adj] in
private theorem two_mem (hc : G.Connected) {x a z : V} (ne : x≠z)
    (no : ¬G.Adj x z) (xa : G.Adj x a) (az : G.Adj a z) : z∈evenOthers G x := by
  have lo := (hc x z).one_lt_dist_of_ne_of_not_adj ne no
  have hi := G.dist_le (Walk.cons xa (.cons az .nil))
  change G.dist x z≤2 at hi
  exact mem_even_others ne.symm (by rw [show G.dist x z=2 by omega]; exact ⟨1,rfl⟩)
omit [Nontrivial V] in
theorem boundary (L : Layout G A B p y) (hc : G.Connected)
    (sides : Graph189CutSides.CutSides G A B {p,q}) (yp : G.Adj y p) (yq : ¬G.Adj y q) :
    (¬G.Adj p q) ∧ (∀ u∈L.U, ¬G.Adj u q) := by
  have nq : y≠q := fun eq =>
    disjoint_left.mp sides.right_cut (eq ▸ L.uSub L.yU) (by simp)
  have qOut := L.qOut sides
  refine ⟨fun h => qOut (two_mem hc nq yq yp h),?_⟩
  intro u uu uq
  rcases L.center u uu with rfl|yu
  · exact yq uq
  · exact qOut (two_mem hc nq yq yu uq)
theorem high_gate (L : Layout G A B p y) (hc : G.Connected)
    (cap : ∀ v, G.distEven v≤1+G.secondSmallestDegree)
    (sides : Graph189CutSides.CutSides G A B {p,q})
    (highY : G.secondSmallestDegree ≤ G.degree y) :
    ∀ w∈L.W, G.secondSmallestDegree ≤ G.degree w → G.Adj L.gate w := by
  intro w hw highW
  have ne : y≠w := fun eq => disjoint_left.mp L.apart L.yU (eq.symm ▸ hw)
  have no := L.noCross y L.yU w hw
  have low := (hc y w).one_lt_dist_of_ne_of_not_adj ne no
  have upper := high_distance_four hc cap highY highW
  have odd : ¬Even (G.dist y w) := fun even => L.wOut sides hw (mem_even_others ne.symm even)
  rw [Nat.even_iff] at odd
  have three : G.dist y w=3 := by omega
  obtain ⟨P,lp⟩ := (hc y w).exists_walk_length_eq_dist
  have len : P.length=3 := lp.trans three
  let v := P.getVert 2
  have ends : P.getVert 3=w := by rw [←len,P.getVert_length]
  have vw : G.Adj v w := by
    simpa only [v,ends] using P.adj_getVert_succ (show 2 < P.length by omega)
  have first : G.Adj y (P.getVert 1) := by
    simpa using P.adj_getVert_succ (show 0 < P.length by omega)
  have mid : G.Adj (P.getVert 1) v := P.adj_getVert_succ (show 1 < P.length by omega)
  have dh := G.dist_le (Walk.cons first (.cons mid .nil))
  change G.dist y v≤2 at dh
  have dt := hc.dist_triangle (u:=y) (v:=v) (w:=w)
  rw [three,dist_eq_one_iff_adj.mpr vw] at dt
  have two : G.dist y v=2 := by omega
  have vne : v≠y := by
    intro eq
    have h := two
    rw [eq,dist_self] at h
    omega
  have ev : v∈evenOthers G y :=
    mem_even_others vne (by rw [two]; exact ⟨1,rfl⟩)
  rw [L.row] at ev
  rcases mem_insert.mp ev with eq|inA
  · exact eq ▸ vw
  · exact (sides.no_cross v (mem_filter.mp inA).1 w (L.wSub hw) vw).elim
omit [Nontrivial V] in
private theorem private_degree (sides : Graph189CutSides.CutSides G A B {p,q})
    {a : V} (aa : a∈A) (aq : ¬G.Adj a q) : G.degree a ≤ A.card := by
  classical
  have sub : G.neighborFinset a⊆insert p (A.erase a) := by
    intro v hv
    have edge := (G.mem_neighborFinset _ _).mp hv
    rcases sides.cover v with va|vb|vs
    · exact mem_insert_of_mem (mem_erase.mpr ⟨edge.ne.symm,va⟩)
    · exact (sides.no_cross a aa v vb edge).elim
    · rcases (show v=p ∨ v=q by simpa using vs) with rfl|rfl
      · exact mem_insert_self _ _
      · exact (aq edge).elim
  have count := (card_le_card sub).trans (card_insert_le _ _)
  rw [G.card_neighborFinset_eq_degree] at count
  exact count.trans_eq (card_erase_add_one aa)
private theorem few_low (U : Finset V) :
    (U.filter (fun u => ¬G.secondSmallestDegree ≤ G.degree u)).card≤1 := by
  classical
  apply card_le_one.mpr
  intro x hx y hy
  by_contra ne
  obtain h|h := degree_pair (G:=G) x y ne
  · exact (mem_filter.mp hx).2 h
  · exact (mem_filter.mp hy).2 h
private theorem high_contact (hc : G.Connected) (cap : ∀ v, G.distEven v≤1+G.secondSmallestDegree)
    (sides : Graph189CutSides.CutSides G A B {p,q}) (diff : p≠q)
    (smaller : ∀ T : Finset V, T.card<2 → (G.induce {v : V | v∉T}).Connected)
    (connected : (G.induce (B:Set V)).Connected)
    (contacts : (A.filter (G.Adj p)).card+1=G.secondSmallestDegree)
    (bPorts : (B.filter (G.Adj p)).card ≤ G.secondSmallestDegree)
    (large : 2*G.secondSmallestDegree+1 < B.card)
    (triangle : ∀ x y, G.Adj x y → ∃ t, G.Adj x t ∧ G.Adj y t) :
    ∃ y∈B, G.Adj y p ∧ G.secondSmallestDegree ≤ G.degree y := by
  classical
  have size : ({p,q}:Finset V).card=2 := by simp [diff]
  have small : ∀ T : Finset V, T.card<({p,q}:Finset V).card →
      (G.induce {v : V | v∉T}).Connected := by simpa only [size] using smaller
  obtain ⟨x,xb,xp⟩ := (sides.contacts_of_minimum small (by simp : p∈({p,q}:Finset V))).2
  by_cases high : G.secondSmallestDegree ≤ G.degree x
  · exact ⟨x,xb,xp,high⟩
  obtain ⟨t,pt,xt⟩ := triangle p x xp.symm
  rcases sides.cover t with ta|tb|ts
  · exact (sides.no_cross t ta x xb xt.symm).elim
  · exact ⟨t,tb,pt.symm,(degree_pair (G:=G) x t xt.ne).resolve_left high⟩
  · rcases (show t=p ∨ t=q by simpa using ts) with rfl|rfl
    · exact (G.loopless.irrefl _ pt).elim
    · obtain ⟨L⟩ := build hc cap sides connected xb xp contacts bPorts large
      exact (L.private_y hc sides diff xp smaller xt).elim
private theorem common_of_gate (sides : Graph189CutSides.CutSides G A B {p,q})
    (L : Layout G A B p y)
    (allP : ∀ a∈A, G.secondSmallestDegree ≤ G.degree a → G.Adj a p)
    (contacts : (A.filter (G.Adj p)).card+1=G.secondSmallestDegree)
    (least : A.card ≤ L.W.card)
    (highGate : ∀ w∈L.W, G.secondSmallestDegree ≤ G.degree w → G.Adj L.gate w)
    (wbound : (L.W.filter (G.Adj L.gate)).card+1 ≤ G.secondSmallestDegree) :
    ∀ a∈A, G.secondSmallestDegree ≤ G.degree a → G.Adj a q := by
  classical
  intro a aa high
  by_contra privateA
  have large := high.trans (private_degree sides aa privateA)
  obtain ⟨z,za,low⟩ : ∃ z∈A, ¬G.secondSmallestDegree ≤ G.degree z := by
    by_contra! all
    have sub : A⊆A.filter (G.Adj p) := fun u hu =>
      mem_filter.mpr ⟨hu,(allP u hu (all u hu)).symm⟩
    have h := card_le_card sub
    omega
  have highW (w : V) (hw : w∈L.W) : G.secondSmallestDegree ≤ G.degree w := by
    have ne : z≠w := fun eq => disjoint_left.mp sides.apart (eq ▸ za) (L.wSub hw)
    exact (degree_pair (G:=G) z w ne).resolve_left low
  have h := card_le_card (show L.W⊆L.W.filter (G.Adj L.gate) from
    fun w hw => mem_filter.mpr ⟨hw,highGate w hw (highW w hw)⟩)
  omega
theorem order_bound (hc : G.Connected) (cap : ∀ v, G.distEven v≤1+G.secondSmallestDegree)
    (sides : Graph189CutSides.CutSides G A B {p,q}) (diff : p≠q)
    (smaller : ∀ T : Finset V, T.card<2 → (G.induce {v : V | v∉T}).Connected)
    (connected : (G.induce (B:Set V)).Connected)
    (triangle : ∀ x y, G.Adj x y → ∃ t, G.Adj x t ∧ G.Adj y t)
    (degree : 4 ≤ G.secondSmallestDegree) (aSize : G.secondSmallestDegree ≤ A.card+1)
    (bSize : 2*G.secondSmallestDegree+1 < B.card)
    (contacts : (A.filter (G.Adj p)).card+1=G.secondSmallestDegree)
    (allP : ∀ a∈A, G.secondSmallestDegree ≤ G.degree a → G.Adj a p)
    (minimumSide : ∀ C D T, Graph189CutSides.CutSides G C D T → T.card=2 → A.card ≤ C.card) :
    Fintype.card V≤3*G.secondSmallestDegree+2 := by
  classical
  let k := G.secondSmallestDegree
  have aPorts : (A.filter (G.Adj p)).Nonempty := by
    apply card_pos.mp
    omega
  obtain ⟨a,aPort⟩ := aPorts
  obtain ⟨aa,pa⟩ := mem_filter.mp aPort
  have bPorts := contact_bound hc cap sides aa pa.symm
  obtain ⟨y,yb,yp,hy⟩ := high_contact hc cap sides diff smaller connected contacts bPorts bSize triangle
  obtain ⟨L⟩ := build hc cap sides connected yb yp contacts bPorts bSize
  have privateY := L.private_y hc sides diff yp smaller
  obtain ⟨pq,uq⟩ := boundary L hc sides yp privateY
  have highGate := high_gate L hc cap sides hy
  have qs : q∈({p,q}:Finset V) := by simp
  have qg : q≠L.gate := fun e => disjoint_left.mp sides.right_cut (e.symm ▸ L.gate_mem) qs
  have size : ({q,L.gate}:Finset V).card=2 := by simp [qg]
  have least := minimumSide L.W (insert p (A∪L.U)) {q,L.gate} (L.recut sides diff) size
  let H := L.W.filter (fun w => k ≤ G.degree w)
  let D := L.W.filter (G.Adj L.gate)
  have part := card_filter_add_card_filter_not (s:=L.W) (fun w => k ≤ G.degree w)
  have low := few_low (G:=G) L.W
  change (L.W.filter (fun w => ¬k ≤ G.degree w)).card≤1 at low
  have enough : k ≤ H.card+2 := by
    change H.card+(L.W.filter (fun w => ¬k ≤ G.degree w)).card=L.W.card at part
    change k ≤ A.card+1 at aSize
    omega
  have hD : H⊆D := by
    intro w hw
    obtain ⟨ww,wh⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨ww,highGate w ww wh⟩
  have dH := card_le_card hD
  have two : 2 ≤ D.card := by change 4 ≤ k at degree; omega
  have dBound := Graph189TwoCutRecut.gate_arm_row hc cap sides L.split diff L.apart
    L.noCross uq contacts two L.yNear L.nearU yp L.nearGate
  have aCommon := common_of_gate sides L allP contacts least highGate (by omega)
  obtain ⟨f,fw,fq,fh⟩ := Graph189TwoCutRecut.exists_high_q_contact sides L.split L.noCross
    L.noP triangle highGate enough dBound (L.q_contact sides diff smaller)
  have wBudget : H.card+(if G.Adj L.gate q then 1 else 0)+1 ≤ k := by
    change D.card+(if G.Adj L.gate q then 1 else 0)+1 ≤ k at dBound
    omega
  exact Graph189TwoCutRecut.final_bound hc cap sides L.split L.apart L.gateU
    L.noCross uq L.noP pq aCommon fw fq (highGate f fw fh).symm fh wBudget
end Graph189TwoCutShallow
end
-- Source module Graph189MissingPrivateMixed
section
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189MissingPrivateMixed
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {p q : V}
theorem sizes_above_moderate (hc : G.Connected) (cap : (univ.image (distEven G)).max' (by simp)≤1+G.secondSmallestDegree)
    (large : 7 ≤ G.secondSmallestDegree) (minimum : 3 ≤ G.minDegree)
    (nBig : 3*G.secondSmallestDegree+2 < Fintype.card V) (sides : Graph189CutSides.CutSides G A B S)
    (sc : S.card ≤ G.vertexConnectivity) (pair : S={p,q}) (ne : p≠q)
    (connectedB : (G.induce (B:Set V)).Connected)
    (shallow : ∀x∈A,G.secondSmallestDegree ≤ G.degree x → ∃i∈S,G.Adj i x)
    (freeB : ∀x∈B,¬(G.Adj x p ∧ G.Adj x q))
    (missing : ∀x∈A,G.Adj x q → G.Adj x p)
    (chosen : (∀ C D T, Graph189CutSides.CutSides G C D T → T.card=2 → A.card ≤ C.card) ∨ B.card ≤ A.card) :
    A.card ≤ G.secondSmallestDegree ∧ B.card≤2*G.secondSmallestDegree+1 := by
  classical
  let k := G.secondSmallestDegree
  have sz : S.card=2 := by simp [pair,ne]
  have two : 2 ≤ G.vertexConnectivity := by omega
  have ps : p∈S := by simp [pair]
  have point (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    simpa only [Nat.add_comm] using (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  have smaller (T : Finset V) (ht : T.card<2) : (G.induce {x : V | x∉T}).Connected :=
    Graph189CutSides.connected_after_smaller_deletion T (ht.trans_le two)
  obtain ⟨_,⟨y,yb,yp⟩⟩ := sides.contacts_of_minimum (fun T h => smaller T (h.trans_eq sz)) ps
  have bound := Graph189PrivateContactProfile.ports hc sides.swap pair ne sc point yb yp
    (fun yq => freeB y yb ⟨yp,yq⟩)
  let P := A.filter (G.Adj p)
  change P.card+1 ≤ k at bound
  have all (x : V) (xa : x∈A) (port : ∃i∈S,G.Adj i x) : G.Adj x p := by
    obtain ⟨i,si,ix⟩ := port
    rcases (show i=p ∨ i=q by simpa [pair] using si) with h|h
    · exact (h ▸ ix).symm
    · exact missing x xa (h ▸ ix).symm
  have allHigh (x : V) (xa : x∈A) (high : k ≤ G.degree x) := all x xa (shallow x xa high)
  by_cases highA : ∃x∈A,k ≤ G.degree x
  swap
  · obtain ⟨z,_,degree⟩ := Graph189ShallowCommonOrder.no_high sides sc sz highA
    have h := minimum.trans (G.minDegree_le_degree z)
    omega
  have equivalent : A.filter (fun x => ∃i∈S,G.Adj i x)=P := by
    ext x
    constructor
    · intro h
      obtain ⟨xa,port⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨xa,(all x xa port).symm⟩
    · intro h
      obtain ⟨xa,px⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨xa,p,ps,px⟩
  by_cases few : P.card+2 ≤ k
  · have h := Graph189ShallowCommonOrder.few_ports hc sides sz point shallow highA (by rwa [equivalent])
    omega
  have exactP : P.card+1=k := by omega
  have one : (A\P).card≤1 := card_le_one.mpr (by
    intro x hx y hy
    by_contra ne
    have low (v : V) (h : v∈A\P) (hi : k ≤ G.degree v) : False := by
      obtain ⟨va,out⟩ := mem_sdiff.mp h
      exact out (mem_filter.mpr ⟨va,(allHigh v va hi).symm⟩)
    exact (degree_pair (G:=G) x y ne).elim (low x hx) (low y hy))
  have count := card_sdiff_add_card_eq_card (show P⊆A from filter_subset _ _)
  have upperA : A.card ≤ k := by omega
  have lowerA : k ≤ A.card+1 := by
    have inA := card_le_card (show P⊆A from filter_subset _ _)
    omega
  by_cases bBig : 2*k+1 < B.card
  swap
  · exact ⟨upperA,by omega⟩
  have minimal := chosen.resolve_right (show ¬B.card ≤ A.card by omega)
  have cut : Graph189CutSides.CutSides G A B {p,q} := pair ▸ sides
  have short := Graph189TwoCutShallow.order_bound hc (fun v => by simpa only [Nat.add_comm] using point v)
    cut ne smaller connectedB (fun x y e => Graph189CleanSideCounts.edge_triangle hc point nBig e)
    (by change 4 ≤ k; omega) lowerA bBig exactP allHigh minimal
  change Fintype.card V≤3*k+2 at short
  omega
end Graph189MissingPrivateMixed
end
-- Source module Graph189MixedCensus
section
open SimpleGraph Finset Graph189DeepCommonPair Graph189SmallMixedPair
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189MixedCensus
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {p q : V}
abbrev Bounds (G : SimpleGraph V) [DecidableRel G.Adj] (A B S : Finset V) : Prop :=
  let k := G.secondSmallestDegree
  Fintype.card V ≤ 5*k-5 ∧
    ((B.card+1≤2*k ∧ A.card<2*(k-1)+(ports G A S).card) ∨
     (A.card+1≤2*k ∧ B.card<2*(k-1)+(ports G B S).card)) ∧
    min (max 1 (A.card-(2*k-4))) (max 2 (A.card-(2*k-3)))+(B.card-(2*k-2))+3 ≤ k
theorem sharp_bounds (hc : G.Connected) (cap : (univ.image (distEven G)).max' (by simp)≤1+G.secondSmallestDegree)
    (large : 7 ≤ G.secondSmallestDegree) (minimum : 3 ≤ G.minDegree)
    (big : 3*G.secondSmallestDegree+2 < Fintype.card V) (upper : Fintype.card V≤5*G.secondSmallestDegree-5)
    (sides : Graph189CutSides.CutSides G A B S) (pair : S={p,q}) (ne : p≠q) (sc : S.card ≤ G.vertexConnectivity)
    (nonadj : ¬G.Adj p q) (free : ∀x∈B,¬(G.Adj x p ∧ G.Adj x q))
    (conA : (G.induce (A:Set V)).Connected) (conB : (G.induce (B:Set V)).Connected)
    (choose : (B.card+1≤2*G.secondSmallestDegree ∧ A.card<2*(G.secondSmallestDegree-1)+(ports G A S).card) ∨
      (A.card+1≤2*G.secondSmallestDegree ∧ B.card<2*(G.secondSmallestDegree-1)+(ports G B S).card))
    (loss : min (max 1 (A.card-(2*G.secondSmallestDegree-4))) (max 2 (A.card-(2*G.secondSmallestDegree-3)))+(B.card-(2*G.secondSmallestDegree-2))+3 ≤ G.secondSmallestDegree) :
    Bounds G A B S := ⟨upper, choose, loss⟩
theorem weak_bounds (hc : G.Connected) (cap : (univ.image (distEven G)).max' (by simp)≤1+G.secondSmallestDegree)
    (large : 7 ≤ G.secondSmallestDegree) (minimum : 3 ≤ G.minDegree)
    (big : 3*G.secondSmallestDegree+2 < Fintype.card V) (upper : Fintype.card V≤5*G.secondSmallestDegree-5)
    (sides : Graph189CutSides.CutSides G A B S) (pair : S={p,q}) (ne : p≠q) (sc : S.card ≤ G.vertexConnectivity)
    (nonadj : ¬G.Adj p q) (free : ∀x∈B,¬(G.Adj x p ∧ G.Adj x q))
    (conA : (G.induce (A:Set V)).Connected) (conB : (G.induce (B:Set V)).Connected)
    (choose : (B.card+1≤2*G.secondSmallestDegree ∧ A.card<2*(G.secondSmallestDegree-1)+(ports G A S).card) ∨
      (A.card+1≤2*G.secondSmallestDegree ∧ B.card<2*(G.secondSmallestDegree-1)+(ports G B S).card))
    (loss : max 1 (A.card-(2*G.secondSmallestDegree-4))+(B.card-(2*G.secondSmallestDegree-2))+3 ≤ G.secondSmallestDegree) :
    Bounds G A B S :=
  sharp_bounds hc cap large minimum big upper sides pair ne sc nonadj free conA conB choose (by omega)
private theorem port_sum_census (W : Finset V) (pair : S={p,q}) :
    (ports G W S).card+(W.filter (fun x => G.dist p x≠1 ∧ G.dist q x≠1)).card=W.card := by
  classical
  have eq : W.filter (fun v => ¬∃i∈S,G.Adj i v)=W.filter (fun v => G.dist p v≠1 ∧ G.dist q v≠1) := by
    ext v
    simp [pair,dist_eq_one_iff_adj,not_or]
  simpa only [ports,←eq] using (card_filter_add_card_filter_not (s:=W) (p:=fun v => ∃i∈S,G.Adj i v))
theorem balanced_bounds (hc : G.Connected) (cap : (univ.image (distEven G)).max' (by simp)≤1+G.secondSmallestDegree)
    (large : 7 ≤ G.secondSmallestDegree) (minimum : 3 ≤ G.minDegree) (big : 3*G.secondSmallestDegree+2 < Fintype.card V)
    (sides : Graph189CutSides.CutSides G A B S) (pair : S={p,q}) (ne : p≠q) (sc : S.card ≤ G.vertexConnectivity)
    (nonadj : ¬G.Adj p q) (free : ∀x∈B,¬(G.Adj x p ∧ G.Adj x q))
    (conA : (G.induce (A:Set V)).Connected) (conB : (G.induce (B:Set V)).Connected)
    (ordA : A.card+1≤2*G.secondSmallestDegree) (ordB : B.card+1≤2*G.secondSmallestDegree) :
    Bounds G A B S := by
  classical
  have n := total sides (by simp [pair,ne])
  have point (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    simpa only [Nat.add_comm] using (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  have many := Graph189BalancedPair.two_contacts hc point sides sc pair nonadj big
  have sub : A.filter (G.Adj p)⊆ports G A S := fun x hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1,p,by simp [pair],(mem_filter.mp hx).2⟩
  have sz := card_le_card sub
  exact weak_bounds hc cap large minimum big (by omega) sides pair ne sc nonadj free conA conB (Or.inl ⟨ordB,by omega⟩) (by omega)
theorem shallow_bounds (hc : G.Connected) (cap : (univ.image (distEven G)).max' (by simp)≤1+G.secondSmallestDegree)
    (large : 7 ≤ G.secondSmallestDegree) (small : G.secondSmallestDegree≤10) (minimum : 3 ≤ G.minDegree)
    (big : 3*G.secondSmallestDegree+2 < Fintype.card V)
    (sides : Graph189CutSides.CutSides G A B S) (pair : S={p,q}) (ne : p≠q) (sc : S.card ≤ G.vertexConnectivity)
    (nonadj : ¬G.Adj p q) (free : ∀x∈B,¬(G.Adj x p ∧ G.Adj x q))
    (conA : (G.induce (A:Set V)).Connected) (conB : (G.induce (B:Set V)).Connected)
    (shallow : ∀x∈A,G.secondSmallestDegree ≤ G.degree x → ∃i∈S,G.Adj i x) (wide : 2*G.secondSmallestDegree ≤ B.card)
    (common : ∃x∈A,∀i∈S,G.Adj x i)
    (privateP : ∃x∈A,G.Adj x p ∧ ¬G.Adj x q) (privateQ : ∃x∈A,G.Adj x q ∧ ¬G.Adj x p) :
    Bounds G A B S := by
  classical
  have n := total sides (by simp [pair,ne])
  have point (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    simpa only [Nat.add_comm] using (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  obtain ⟨a,count,limit⟩ := Graph189ShallowMixedPair.census_with_ports hc sides pair ne nonadj sc conA point wide
    shallow free common privateP privateQ
  change 2*Fintype.card V≤6*G.secondSmallestDegree+(ports G B S).card at count
  change (ports G B S).card ≤ G.secondSmallestDegree at limit
  exact weak_bounds hc cap large minimum big (by omega) sides pair ne sc nonadj free conA conB (Or.inr ⟨by omega,by omega⟩) (by omega)
theorem clean_bounds (hc : G.Connected) (cap : (univ.image (distEven G)).max' (by simp)≤1+G.secondSmallestDegree)
    (large : 7 ≤ G.secondSmallestDegree) (minimum : 3 ≤ G.minDegree) (big : 3*G.secondSmallestDegree+2 < Fintype.card V)
    (floor : 4*G.secondSmallestDegree ≤ Fintype.card V+5)
    (sides : Graph189CutSides.CutSides G A B S) (pair : S={p,q}) (ne : p≠q) (sc : S.card ≤ G.vertexConnectivity)
    (nonadj : ¬G.Adj p q) (cleanB : Graph189CleanSideCounts.Clean G B p q)
    (conA : (G.induce (A:Set V)).Connected) (conB : (G.induce (B:Set V)).Connected)
    (common : ∃x∈A,∀i∈S,G.Adj x i) : Bounds G A B S := by
  classical
  let k := G.secondSmallestDegree
  let R (W : Finset V) := (W.filter (fun x => G.dist p x≠1 ∧ G.dist q x≠1)).card
  let T := A.filter (fun v => G.dist p v=1 ∧ G.dist q v=1)
  have n := total sides (by simp [pair,ne])
  have lo : 7 ≤ k := large
  change 4*k ≤ Fintype.card V+5 at floor
  have point (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    simpa only [Nat.add_comm] using (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  have row := Graph189CleanPairOrder.nonport_order hc point sides.swap pair ne sc big cleanB
  change Fintype.card V+R B+R A+T.card≤4*k+2 at row
  have col := Graph189PrivateContactProfile.order_of_common hc sides pair ne sc point cleanB.private_ports common
  change A.card+3≤2*k+R A at col
  obtain ⟨z,za,both⟩ := common
  have share : 1 ≤ T.card := card_pos.mpr ⟨z,mem_filter.mpr ⟨za,dist_eq_one_iff_adj.mpr (both p (by simp [pair])).symm,
    dist_eq_one_iff_adj.mpr (both q (by simp [pair])).symm⟩⟩
  have marks : (ports G B S).card ≤ k := port_bound hc sides point za both
  have sumB : (ports G B S).card+R B=B.card := port_sum_census _ pair
  have sumA : (ports G A S).card+R A=A.card := port_sum_census _ pair
  have two := Graph189DirtyRoutes.contacts hc point sides.swap pair sc big cleanB.private_ports
  obtain ⟨x,xp,y,yp,xy⟩ := one_lt_card.mp two
  have reg (v : V) (vc : v∈B) (h : k ≤ G.degree v) : k ≤ B.card := by
    let t : B := ⟨v,vc⟩
    have drop := Graph189CleanSideRoute.loss sides.swap pair cleanB.private_ports t
    have room := (G.induce (B:Set V)).degree_lt_card_verts t
    change _ < Fintype.card B at room
    rw [Fintype.card_coe] at room
    change G.degree v ≤ _+1 at drop
    omega
  have bmin := (degree_pair (G:=G) x y xy).elim (reg x (mem_filter.mp xp).1) (reg y (mem_filter.mp yp).1)
  by_cases bal : A.card+1≤2*k ∧ B.card+1≤2*k
  · exact balanced_bounds hc cap large minimum big sides pair ne sc nonadj cleanB.private_ports conA conB bal.1 bal.2
  apply sharp_bounds hc cap (by omega) minimum big (by change Fintype.card V≤5*k-5; omega) sides pair ne sc nonadj cleanB.private_ports conA conB
  · left; change B.card+1≤2*k ∧ A.card<2*(k-1)+(ports G A S).card
    constructor <;> omega
  · change min (max 1 (A.card-(2*k-4))) (max 2 (A.card-(2*k-3)))+(B.card-(2*k-2))+3 ≤ k
    omega
theorem nonadjacent_bounds (hc : G.Connected) (cap : (univ.image (distEven G)).max' (by simp)≤1+G.secondSmallestDegree)
    (large : 7 ≤ G.secondSmallestDegree) (minimum : 3 ≤ G.minDegree)
    (big : 3*G.secondSmallestDegree+2 < Fintype.card V) (floor : 4*G.secondSmallestDegree ≤ Fintype.card V+5)
    (sides : Graph189CutSides.CutSides G A B S) (sc : S.card ≤ G.vertexConnectivity)
    (pair : S={p,q}) (ne : p≠q) (nonadj : ¬G.Adj p q) (conA : (G.induce (A:Set V)).Connected)
    (conB : (G.induce (B:Set V)).Connected)
    (common : ∃u∈A,∀i∈S,G.Adj u i) (free : ∀x∈B,¬(G.Adj x p ∧ G.Adj x q))
    (chosen : (∀ C D T, Graph189CutSides.CutSides G C D T → T.card=2 → A.card ≤ C.card) ∨ B.card ≤ A.card) :
    Bounds G A B S := by
  classical
  have point (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    simpa only [Nat.add_comm] using (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  have sz : S.card=2 := by simp [pair,ne]
  by_cases cleanB : Graph189CleanSideCounts.Clean G B p q
  · exact clean_bounds hc cap large minimum big floor sides pair ne sc nonadj cleanB conA conB common
  have aSize := Graph189DirtySideOrder.order hc point sides.swap pair ne sc conB free cleanB
  by_cases hasDeep : ∃y,Deep G A S y
  · obtain ⟨y,deep⟩ := hasDeep
    obtain ⟨z,za,com⟩ := common
    exact balanced_bounds hc cap (by omega) minimum big sides pair ne sc nonadj free conA conB aSize
      (Graph189MixedDeepCounts.opposite hc point sides.swap sc sz deep za com)
  have shallow (x : V) (xa : x∈A) (high : G.secondSmallestDegree ≤ G.degree x) : ∃i∈S,G.Adj i x := by
    by_contra! miss
    exact hasDeep ⟨x,xa,high,miss⟩
  by_cases wide : 2*G.secondSmallestDegree ≤ B.card
  swap
  · exact balanced_bounds hc cap (by omega) minimum big sides pair ne sc nonadj free conA conB aSize (by omega)
  have missingCase {i j : V} (eq : S={i,j}) (diff : i≠j)
      (absent : ∀x∈A,G.Adj x j → G.Adj x i) (fb : ∀x∈B,¬(G.Adj x i ∧ G.Adj x j)) :
      Bounds G A B S := by
    obtain ⟨aSize,bSize⟩ := Graph189MissingPrivateMixed.sizes_above_moderate hc cap large minimum big sides sc eq diff
      conB shallow fb absent chosen
    have mp := Graph189DirtyRoutes.contacts hc point sides.swap pair sc big free
    have mq := Graph189DirtyRoutes.contacts hc point sides.swap (pair.trans (Finset.pair_comm _ _)) sc big (fun _ hx e => free _ hx e.symm)
    have dis : Disjoint (B.filter (G.Adj p)) (B.filter (G.Adj q)) := disjoint_left.mpr (by
      intro v vp vq
      exact free v (mem_filter.mp vp).1 ⟨(mem_filter.mp vp).2.symm,(mem_filter.mp vq).2.symm⟩)
    have inc : B.filter (G.Adj p)∪B.filter (G.Adj q)⊆ports G B S := by
      intro v hv
      rcases mem_union.mp hv with h|h
      · exact mem_filter.mpr ⟨(mem_filter.mp h).1,p,by simp [pair],(mem_filter.mp h).2⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp h).1,q,by simp [pair],(mem_filter.mp h).2⟩
    have four := card_le_card inc
    rw [card_union_of_disjoint dis] at four
    have n := total sides sz
    have small : G.secondSmallestDegree ≤ 10 := by omega
    exact weak_bounds hc cap large minimum big (by omega) sides pair ne sc nonadj free conA conB (Or.inr ⟨by omega,by omega⟩) (by omega)
  by_cases qOnly : ∃x∈A,G.Adj x q ∧ ¬G.Adj x p
  swap
  · exact missingCase pair ne (fun x xa xq => by by_contra xp; exact qOnly ⟨x,xa,xq,xp⟩) free
  by_cases pOnly : ∃x∈A,G.Adj x p ∧ ¬G.Adj x q
  · obtain ⟨_, count, limit⟩ := Graph189ShallowMixedPair.census_with_ports hc sides pair ne nonadj sc conA point wide
      shallow free common pOnly qOnly
    change 2*Fintype.card V ≤ 6*G.secondSmallestDegree + (ports G B S).card at count
    change (ports G B S).card ≤ G.secondSmallestDegree at limit
    have small : G.secondSmallestDegree ≤ 10 := by omega
    exact shallow_bounds hc cap (by omega) small minimum big sides pair ne sc nonadj free conA conB shallow wide common pOnly qOnly
  exact missingCase (pair.trans (Finset.pair_comm _ _)) ne.symm
    (fun x xa xp => by by_contra xq; exact pOnly ⟨x,xa,xp,xq⟩) (fun x xb h => free x xb h.symm)
end Graph189MixedCensus
end
-- Source module Graph189MixedLeaf
section
open SimpleGraph Finset
namespace Graph189MixedLeaf
theorem census : ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
    (∀ x, G.distEven x ≤ 1+G.secondSmallestDegree) →
    7 ≤ G.secondSmallestDegree → 3*G.secondSmallestDegree+3 ≤ Fintype.card V →
    4*G.secondSmallestDegree ≤ Fintype.card V+5 → 3 ≤ G.minDegree → G.vertexConnectivity=2 →
    let cut := fun (A B S : Finset V) => A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ Disjoint A S ∧ Disjoint B S ∧ (∀x, x∈A ∨ x∈B ∨ x∈S) ∧ (∀u∈A, ∀v∈B, ¬G.Adj u v)
    ∀ (A B : Finset V) (p q : V), p≠q → cut A B {p,q} →
    (G.induce (A:Set V)).Connected → (G.induce (B:Set V)).Connected →
    (∀v∈B, ¬(G.Adj v p ∧ G.Adj v q)) → ¬G.Adj p q → (∃v∈A,∀i∈({p,q}:Finset V),G.Adj v i) →
    ((∀ C D T,cut C D T → T.card=2 → A.card ≤ C.card) ∨ B.card ≤ A.card) →
    let k := G.secondSmallestDegree
    let marks := fun (X : Finset V) => (X.filter (fun x => ∃i∈({p,q}:Finset V),G.Adj i x)).card
    Fintype.card V ≤ 5*k-5 ∧
    ((B.card+1≤2*k ∧ A.card<2*(k-1)+marks A) ∨ (A.card+1≤2*k ∧ B.card<2*(k-1)+marks B)) ∧
    min (max 1 (A.card-(2*k-4))) (max 2 (A.card-(2*k-3)))+(B.card-(2*k-2))+3 ≤ k := by
  dsimp only
  intro V _ _ _ G _ hc point seven large floor minimum conn A B p q ne raw conA conB free edge common chosen
  classical
  obtain ⟨an,bn,ab,as_,bs,cover,cross⟩ := raw
  have sides : Graph189CutSides.CutSides G A B {p,q} := ⟨an,bn,ab,as_,bs,cover,cross⟩
  have cap : (univ.image (distEven G)).max' (by simp) ≤ 1+G.secondSmallestDegree := by
    apply max'_le
    rintro _ mem
    obtain ⟨z,_,rfl⟩ := mem_image.mp mem
    exact point z
  have sc : ({p,q}:Finset V).card ≤ G.vertexConnectivity := by simp [ne,conn]
  have choice : (∀ C D T, Graph189CutSides.CutSides G C D T → T.card=2 → A.card ≤ C.card) ∨ B.card ≤ A.card := by
    rcases chosen with least|size
    · exact Or.inl (fun C D T part h => least C D T ⟨part.left_nonempty,part.right_nonempty,part.apart,
        part.left_cut,part.right_cut,part.cover,part.no_cross⟩ h)
    · exact Or.inr size
  exact Graph189MixedCensus.nonadjacent_bounds hc cap seven minimum (by omega) floor sides sc rfl ne edge conA conB common free choice
end Graph189MixedLeaf
end
theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H3 := Graph189MixedLeaf.census
