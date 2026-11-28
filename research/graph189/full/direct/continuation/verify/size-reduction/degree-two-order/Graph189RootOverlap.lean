import Graph189EccFourCombined
import Graph189R1Metric
import Mathlib.Data.Finset.Powerset

/-! A degree-two root bounds the order in Written on the Wall II, Graph 189.

The root-overlap argument is part of @ali-hamdan-007’s Graph 189 proof.
The minimal-cover argument adapts Graph189ThirdLayer. The distance-five
endpoint and diameter estimates are from the R1 reduction by @computerfreak97.
The final step uses Graph189EccFourCombined from the existing research library.
-/

section
open SimpleGraph Finset
namespace Graph189RootOverlap
variable {V : Type*} [Fintype V]
noncomputable def layer (G : SimpleGraph V) (z : V) (n : ℕ) : Finset V := by
  classical
  exact univ.filter (fun v => G.dist z v = n)
@[simp] theorem in_layer {G : SimpleGraph V} {z y : V} {n : ℕ} :
    y ∈ layer G z n ↔ G.dist z y = n := by classical simp [layer]
-- The private-cover and two-edge witnesses adapt the research fork's Graph189ThirdLayer.
private theorem minimal_cover (A B : Finset V) (R : V → V → Prop)
    (hc : ∀ b ∈ B, ∃ a ∈ A, R a b) :
    ∃ T ⊆ A, (∀ b ∈ B, ∃ a ∈ T, R a b) ∧
      ∀ a ∈ T, ∃ b ∈ B, R a b ∧ ∀ a' ∈ T, a' ≠ a → ¬ R a' b := by
  classical
  let covers (S : Finset V) := ∀ b ∈ B, ∃ a ∈ S, R a b
  let family := A.powerset.filter covers
  have ha : A ∈ family := mem_filter.mpr ⟨mem_powerset.mpr (fun _ h => h), hc⟩
  obtain ⟨T,hT,hmin⟩ := family.exists_min_image Finset.card ⟨A,ha⟩
  obtain ⟨hsub,hcovers⟩ := mem_filter.mp hT
  have hsub' := mem_powerset.mp hsub
  refine ⟨T,hsub',hcovers,?_⟩
  intro a haT
  have missing : ¬ covers (T.erase a) := by
    intro h
    have hs : T.erase a ∈ family := mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset a T).trans hsub'),h⟩
    exact (not_le_of_gt (card_erase_lt_of_mem haT)) (hmin _ hs)
  change ¬ (∀ b ∈ B, ∃ a' ∈ T.erase a, R a' b) at missing
  push Not at missing
  obtain ⟨b,hb,hprivate⟩ := missing
  obtain ⟨x,hx,hxb⟩ := hcovers b hb
  have hxa : x = a := by
    by_contra h
    exact hprivate x (mem_erase.mpr ⟨h,hx⟩) hxb
  exact ⟨b,hb,hxa ▸ hxb,fun a' ha' hdiff => hprivate a' (mem_erase.mpr ⟨hdiff,ha'⟩)⟩

omit [Fintype V] in
private theorem predecessor {G : SimpleGraph V} {z y : V} {d : ℕ}
    (h : G.dist z y = d+1) : ∃ p, G.dist z p = d ∧ G.Adj p y := by
  have hr : G.dist y z = d+1 := by rwa [dist_comm]
  have hpos : G.Reachable y z := Reachable.of_dist_ne_zero (by omega)
  obtain ⟨walk,hlen⟩ := hpos.exists_walk_length_eq_dist
  cases walk with
  | nil => simp at h
  | cons hy tail =>
    rename_i p
    have hlen' : tail.length = d := by rw [Walk.length_cons,hr] at hlen; omega
    have hle : G.dist z p ≤ d := by rw [dist_comm]; exact hlen' ▸ G.dist_le tail
    have ht := hy.diff_dist_adj (u := z)
    exact ⟨p,by omega,hy.symm⟩

omit [Fintype V] in
private theorem dist_two {G : SimpleGraph V} {x y q : V}
    (hne : x ≠ y) (hna : ¬G.Adj x y) (h1 : G.Adj x q) (h2 : G.Adj q y) :
    G.dist x y = 2 := by
  let w : G.Walk x y := .cons h1 (.cons h2 .nil)
  have hlo := w.reachable.one_lt_dist_of_ne_of_not_adj hne hna
  have hhi : G.dist x y ≤ 2 := G.dist_le w
  omega


omit [Fintype V] in
private theorem second_step {G : SimpleGraph V} (hc : G.Connected) (z y : V)
    (h : 2 ≤ G.dist z y) : ∃ b, G.dist z b = 2 ∧ G.dist z y = 2 + G.dist b y := by
  generalize hd : G.dist z y = d at h ⊢
  induction d using Nat.strong_induction_on generalizing y with
  | h d ih =>
    by_cases e : d=2
    · exact ⟨y,hd.trans e,by simp [e]⟩
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d≠0 by omega)
      obtain ⟨p,hp,hpy⟩ := predecessor hd
      obtain ⟨b,hb,split⟩ := ih m (by omega) p hp (by omega)
      have up := hc.dist_triangle (u:=b) (v:=p) (w:=y)
      rw [dist_eq_one_iff_adj.mpr hpy] at up
      have low := hc.dist_triangle (u:=z) (v:=b) (w:=y)
      exact ⟨b,hb,by omega⟩

/-- An arbitrary supplied cover of the distance-two layer gives a root-specific
order estimate. The root can have any eccentricity. -/
theorem double_overlap_order (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (z : V) (k : ℕ) (cap : ∀ v, G.distEven v ≤ k+1) (R : Finset V)
    (arms : ∀ a ∈ R, G.Adj z a)
    (covers : ∀ b ∈ layer G z 2, ∃ a ∈ R, G.Adj a b)
    (armsTwo : R.card = 2) (degree : G.degree z = 2) (hk : 4 ≤ k) (f : V)
    (far : 3 ≤ G.dist z f) (odd : ¬Even (G.dist z f))
    (shared : ∀ a ∈ R, Even (G.dist a f))
    (g : V) (fg : f ≠ g) (far' : 3 ≤ G.dist z g) (odd' : ¬Even (G.dist z g))
    (shared' : ∀ a ∈ R, Even (G.dist a g)) : Fintype.card V ≤ 3*k-1 := by
  classical
  obtain ⟨T,hTR,hTc,hTp⟩ := minimal_cover R (layer G z 2) G.Adj covers
  let port (a : V) : V := if h : a ∈ T then (hTp a h).choose else z
  have hp (a : V) (h : a ∈ T) : G.dist z (port a) = 2 ∧ G.Adj a (port a) ∧
      ∀ a' ∈ T, a' ≠ a → ¬ G.Adj a' (port a) := by
    simpa [port,h] using (hTp a h).choose_spec
  have hA (a : V) (h : a ∈ T) : G.dist z a = 1 := dist_eq_one_iff_adj.mpr (arms a (hTR h))
  let evenSet (a : V) := (univ.filter (fun v => Even (G.dist a v))).erase a
  have quota (a : V) : (evenSet a).card ≤ k := by
    have self : a ∈ univ.filter (fun v => Even (G.dist a v)) := by simp
    have bound := cap a
    change (univ.filter (fun v => Even (G.dist a v))).card ≤ k+1 at bound
    unfold evenSet
    rw [card_erase_of_mem self]
    omega
  have evenMem {a v : V} (n : a ≠ v) (ev : Even (G.dist a v)) : v ∈ evenSet a :=
    mem_erase.mpr ⟨Ne.symm n, mem_filter.mpr ⟨mem_univ _,ev⟩⟩
  let F := univ.filter (fun v => 3 ≤ G.dist z v ∧ ¬ Even (G.dist z v))
  let W (a : V) := F.filter (fun c => c ∈ evenSet a)
  have cov : F ⊆ T.biUnion W := by
    intro c hcF
    obtain ⟨far,odd⟩ := (mem_filter.mp hcF).2
    obtain ⟨b,hb,hsplit⟩ := second_step hc z c (by omega)
    obtain ⟨a,ha,hab⟩ := hTc b (in_layer.mpr hb)
    have upper := hc.dist_triangle (u:=a) (v:=b) (w:=c)
    rw [dist_eq_one_iff_adj.mpr hab] at upper
    have lower := hc.dist_triangle (u:=z) (v:=a) (w:=c)
    have unit := hA a ha
    have distinct : a ≠ c := by rintro rfl; omega
    have even : Even (G.dist a c) := by rw [Nat.even_iff] at odd ⊢; omega
    exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hcF,evenMem distinct even⟩⟩
  have row (a : V) (ha : a ∈ T) : (W a).card + T.card ≤ k+1 := by
    let f (j : V) := if G.Adj a j then port j else j
    have hzj (j : V) (hj : j ∈ T) : G.dist z (f j) ≤ 2 := by
      by_cases h : G.Adj a j <;> simp [f,h,(hp j hj).1,hA j hj]
    have finj : Set.InjOn f ↑(T.erase a) := by
      intro j hj l hl hEq
      obtain ⟨_,hjT⟩ := mem_erase.mp hj
      obtain ⟨_,hlT⟩ := mem_erase.mp hl
      by_cases hjA : G.Adj a j <;> by_cases hlA : G.Adj a l <;> simp [f,hjA,hlA] at hEq
      · by_contra hne
        exact (hp l hlT).2.2 j hjT hne (hEq ▸ (hp j hjT).2.1)
      · have h1 := (hp j hjT).1; have h2 := hA l hlT; rw [hEq] at h1; omega
      · have h1 := (hp l hlT).1; have h2 := hA j hjT; rw [hEq] at h2; omega
      · exact hEq
    let E := (T.erase a).image f
    have heq : E.card = (T.erase a).card := card_image_of_injOn finj
    have hdis : Disjoint (W a) E := by
      apply Finset.disjoint_left.mpr
      intro x hx hw
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
      have h1 := (mem_filter.mp (mem_filter.mp hx).1).2.1
      have h2 := hzj j (mem_erase.mp hj).2
      omega
    have incl : W a ∪ E ⊆ evenSet a := by
      intro x hx
      rcases mem_union.mp hx with hw|he
      · exact (mem_filter.mp hw).2
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp he
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        suffices hd : G.dist a (f j) = 2 by
          apply evenMem _ (by simp [hd])
          intro eq
          rw [← eq, dist_self] at hd
          omega
        by_cases haj : G.Adj a j
        · simp only [f,if_pos haj]
          have hza := hA a ha
          have hzj' := (hp j hj).1
          apply dist_two _ ((hp j hj).2.2 a ha hne.symm) haj (hp j hj).2.1
          rintro heq'; rw [heq'] at hza; omega
        · simp only [f,if_neg haj]
          exact dist_two hne.symm haj (dist_eq_one_iff_adj.mp (hA a ha)).symm
            (dist_eq_one_iff_adj.mp (hA j hj))
    have hcount := (card_le_card incl).trans (quota a)
    rw [card_union_of_disjoint hdis,heq] at hcount
    have he := card_erase_add_one ha
    omega
  have hsize : T.card ≤ k+1 := by
    rcases T.eq_empty_or_nonempty with he|⟨a,ha⟩
    · simp [he]
    · have := row a ha; omega
  have farCount : F.card ≤ T.card*(k+1-T.card) := by
    calc F.card ≤ (T.biUnion W).card := card_le_card cov
         _ ≤ ∑ a ∈ T, (W a).card := card_biUnion_le
         _ ≤ ∑ _ ∈ T, (k+1-T.card) := sum_le_sum (fun a ha => by have := row a ha; omega)
         _ = T.card*(k+1-T.card) := by simp
  have all : (univ : Finset V) ⊆ (({z} ∪ G.neighborFinset z) ∪ evenSet z) ∪ F := by
    intro v hv
    by_cases same : v = z
    · subst v; simp
    by_cases adj : G.Adj z v
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ ((G.mem_neighborFinset z v).mpr adj)))
    by_cases e : Even (G.dist z v)
    · exact mem_union_left _ (mem_union_right _ (evenMem (Ne.symm same) e))
    have pos := (hc z v).one_lt_dist_of_ne_of_not_adj (Ne.symm same) adj
    exact mem_union_right _ (mem_filter.mpr ⟨hv,by rw [Nat.even_iff] at e; omega, e⟩)
  have one := card_union_le ({z} : Finset V) (G.neighborFinset z)
  have two := card_union_le ({z} ∪ G.neighborFinset z) (evenSet z)
  have three := card_union_le (({z} ∪ G.neighborFinset z) ∪ evenSet z) F
  have hcard := card_le_card all
  rw [card_univ] at hcard
  simp only [card_singleton,G.card_neighborFinset_eq_degree] at one
  have small : F.card + 4 ≤ 2*k := by
    have ht : T.card ≤ 2 := (card_le_card hTR).trans_eq armsTwo
    by_cases twoT : T.card=2
    · obtain ⟨a,b,ne,ab⟩ := Finset.card_eq_two.mp twoT
      have right (x : V) (hx : 3 ≤ G.dist z x) (ho : ¬Even (G.dist z x))
          (sh : ∀ a∈R, Even (G.dist a x)) (u : V) (hu : u∈T) : x ∈ W u := by
        have distinct : u ≠ x := by rintro rfl; have := hA u hu; omega
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hx,ho⟩,
          evenMem distinct (sh u (hTR hu))⟩
      have ha : a ∈ T := by rw [ab]; simp
      have hb : b ∈ T := by rw [ab]; simp
      have sub : ({f,g} : Finset V) ⊆ W a ∩ W b := by
        intro v hv
        rcases (show v=f ∨ v=g by simpa using hv) with rfl|rfl
        · exact mem_inter.mpr ⟨right _ far odd shared a ha,right _ far odd shared b hb⟩
        · exact mem_inter.mpr ⟨right _ far' odd' shared' a ha,right _ far' odd' shared' b hb⟩
      have both := card_le_card sub
      rw [card_pair fg] at both
      have union : F ⊆ W a ∪ W b := by simpa [ab] using cov
      have subset := card_le_card union
      have sum := card_union_add_card_inter (W a) (W b)
      have sa := row a ha
      have sb := row b hb
      omega
    · rcases (show T.card=0 ∨ T.card=1 by omega) with zero|one
      · rw [zero] at farCount
        omega
      · simp [one] at farCount
        omega
  have h := quota z
  omega
end Graph189RootOverlap
end

section
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189RootOverlap
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
variable [DecidableRel G.Adj]
/-- At order at least three times the second-smallest degree, the root has
eccentricity at most four. -/
theorem eccentricity_at_extremal_order (hc : G.Connected)
    (point : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    (hk : 4 ≤ G.secondSmallestDegree) (z : V) (degree : G.degree z=2)
    (largeOrder : 3*G.secondSmallestDegree ≤ Fintype.card V) (f : V) : G.dist z f ≤ 4 := by
  classical
  have cap (u : V) : G.distEven u ≤ G.secondSmallestDegree+1 := by
    simpa only [Nat.add_comm] using point u
  have diameter := diameter_le_five hc point
  have distance (u v : V) : G.dist u v ≤ 5 :=
    (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc)).trans diameter
  by_contra! far
  have df : G.dist z f=5 := by have := distance z f; omega
  have fz : f ≠ z := by rintro rfl; simp at df
  have hi (u : V) (uz : u≠z) : G.secondSmallestDegree ≤ G.degree u :=
    (degree_pair (G:=G) u z uz).resolve_right (by omega)
  have high := hi f fz
  let L := univ.filter (fun w => G.dist z w=4)
  obtain ⟨p,plen⟩ := hc.exists_walk_length_eq_dist z f
  have middle := geodesic hc p plen 0 2 (by decide) (by omega)
  rw [p.getVert_zero] at middle
  let t := p.getVert 2
  have mid : G.dist z t=2 := middle
  have different : z ≠ t := by rintro e; rw [←e] at mid; simp at mid
  have tz : t ∉ L := by simp [L,mid]
  have zz : z ∉ L := by simp [L]
  have all : insert z (insert t L) ⊆ univ.filter (fun w => Even (G.dist z w)) := by
    intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · simp
    rcases mem_insert.mp hw with rfl|hw
    · exact mem_filter.mpr ⟨mem_univ _,by rw [mid]; decide⟩
    · exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp hw).2]; decide⟩
  have count := card_le_card all
  rw [card_insert_of_notMem (show z ∉ insert t L by simp [different,zz]),card_insert_of_notMem tz] at count
  have limit := cap z
  change _ ≤ G.distEven z at count
  obtain ⟨g,ng,other⟩ : ∃ g∈G.neighborFinset f, g ∉ L := by
    by_contra! denied
    have sub : G.neighborFinset f ⊆ L := fun g h => denied g h
    have le := card_le_card sub
    rw [G.card_neighborFinset_eq_degree] at le
    omega
  have adjacent := (G.mem_neighborFinset f g).mp ng
  have noFour : G.dist z g ≠ 4 := by simpa [L] using other
  have adjacentLimits := adjacent.diff_dist_adj (u:=z)
  have dg : G.dist z g=5 := by have := distance z g; omega
  have even (v : V) (dv : G.dist z v=5) (a : V) (mem : a ∈ G.neighborFinset z) : Even (G.dist a v) := by
    have edge := (G.mem_neighborFinset z a).mp mem
    have one := dist_eq_one_iff_adj.mpr edge
    have tri := hc.dist_triangle (u:=z) (v:=a) (w:=v)
    have upper := distance a v
    have ne : G.dist a v ≠ 5 := by
      intro five
      have ends := five_endpoints hc cap a v five
      have first := hi a edge.ne.symm
      have second := hi v (by rintro rfl; simp at dv)
      omega
    have eq : G.dist a v=4 := by omega
    rw [eq]
    decide
  have covers : ∀ b ∈ Graph189RootOverlap.layer G z 2, ∃ a ∈ G.neighborFinset z, G.Adj a b := by
    intro b hb
    have two := Graph189RootOverlap.in_layer.mp hb
    obtain ⟨walk, hlen⟩ := (hc b z).exists_walk_length_eq_dist
    have hdist : G.dist b z = 2 := by rwa [dist_comm]
    rw [hdist] at hlen
    cases walk with
    | nil => simp at hlen
    | cons e walk =>
      rename_i a
      have hlen' : walk.length = 1 := by rw [Walk.length_cons] at hlen; omega
      have hle : G.dist z a ≤ 1 := by rw [dist_comm]; exact hlen' ▸ G.dist_le walk
      have had := e.diff_dist_adj (u := z)
      exact ⟨a, (G.mem_neighborFinset z a).mpr (dist_eq_one_iff_adj.mp (by omega)), e.symm⟩
  have small := double_overlap_order G hc z G.secondSmallestDegree cap
    (G.neighborFinset z) (fun a ha => (G.mem_neighborFinset z a).mp ha) covers
    (by simpa only [G.card_neighborFinset_eq_degree] using degree) degree hk f
    (by omega) (by rw [df]; decide) (even f df) g adjacent.ne
    (by omega) (by rw [dg]; decide) (even g dg)
  omega
end Graph189RootOverlap
end

section
open SimpleGraph
namespace Graph189RootOverlap
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A degree-two vertex forces the order below three times the second-smallest
degree under the conjecture’s even-distance bound. -/
theorem order_of_degree_two (hc : G.Connected)
    (cap : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    (hk : 4 ≤ G.secondSmallestDegree) (z : V) (degree : G.degree z = 2) :
    Fintype.card V ≤ 3*G.secondSmallestDegree-1 := by
  by_contra! large
  have ecc := eccentricity_at_extremal_order hc cap hk z degree (by omega)
  have bound := Graph189EccFour.order_le_three_sigma_sub_one_of_ecc_le_four
    z hc degree ecc (by omega) cap
  omega

end Graph189RootOverlap
end

#print axioms Graph189RootOverlap.order_of_degree_two
