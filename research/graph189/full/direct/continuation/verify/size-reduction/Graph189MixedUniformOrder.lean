import Graph189TwoConnectivityTen
open SimpleGraph Finset Graph189DeepCommonPair
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189SmallMixedPair
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {p q : V}

theorem nonadjacent_no_upper (hc : G.Connected) (cap : (univ.image (distEven G)).max' (by simp)≤1+G.secondSmallestDegree)
    (large : 7≤G.secondSmallestDegree) (minimum : 3≤G.minDegree)
    (big : 3*G.secondSmallestDegree+2<Fintype.card V) (floor : 4*G.secondSmallestDegree≤Fintype.card V+5)
    (sides : Graph189CutSides.CutSides G A B S) (sc : S.card≤G.vertexConnectivity)
    (pair : S={p,q}) (ne : p≠q) (nonadj : ¬G.Adj p q) (conA : (G.induce (A:Set V)).Connected)
    (conB : (G.induce (B:Set V)).Connected)
    (common : ∃u∈A,∀i∈S,G.Adj u i) (free : ∀x∈B,¬(G.Adj x p ∧ G.Adj x q))
    (chosen : (∀ C D T, Graph189CutSides.CutSides G C D T → T.card=2 → A.card≤C.card) ∨ B.card≤A.card) :
    ∃a b,∃r : G.Walk a b,r.IsHamiltonian := by
  classical
  have point (v : V) : G.distEven v≤G.secondSmallestDegree+1 := by
    simpa only [Nat.add_comm] using (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  have sz : S.card=2 := by simp [pair,ne]
  by_cases cleanB : Graph189CleanSideCounts.Clean G B p q
  · exact clean_from_seven hc cap large minimum big floor sides pair ne sc nonadj cleanB conA conB common
  have aSize := Graph189DirtySideOrder.order hc point sides.swap pair ne sc conB free cleanB
  by_cases hasDeep : ∃y,Deep G A S y
  · obtain ⟨y,deep⟩ := hasDeep
    obtain ⟨z,za,com⟩ := common
    exact balanced hc cap (by omega) minimum big sides pair ne sc nonadj free conA conB aSize
      (Graph189MixedDeepCounts.opposite hc point sides.swap sc sz deep za com)
  have shallow (x : V) (xa : x∈A) (high : G.secondSmallestDegree≤G.degree x) : ∃i∈S,G.Adj i x := by
    by_contra! miss
    exact hasDeep ⟨x,xa,high,miss⟩
  by_cases wide : 2*G.secondSmallestDegree≤B.card
  swap
  · exact balanced hc cap (by omega) minimum big sides pair ne sc nonadj free conA conB aSize (by omega)
  have missingCase {i j : V} (eq : S={i,j}) (diff : i≠j)
      (absent : ∀x∈A,G.Adj x j → G.Adj x i) (fb : ∀x∈B,¬(G.Adj x i ∧ G.Adj x j)) :
      ∃a b,∃r : G.Walk a b,r.IsHamiltonian := by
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
    exact mixed hc cap large minimum big (by omega) sides pair ne sc nonadj free conA conB (Or.inr ⟨by omega,by omega⟩) (by omega)
  by_cases qOnly : ∃x∈A,G.Adj x q ∧ ¬G.Adj x p
  swap
  · exact missingCase pair ne (fun x xa xq => by by_contra xp; exact qOnly ⟨x,xa,xq,xp⟩) free
  by_cases pOnly : ∃x∈A,G.Adj x p ∧ ¬G.Adj x q
  · obtain ⟨_, count, limit⟩ := Graph189ShallowMixedPair.census_with_ports hc sides pair ne nonadj sc conA point wide
      shallow free common pOnly qOnly
    change 2*Fintype.card V ≤ 6*G.secondSmallestDegree + (ports G B S).card at count
    change (ports G B S).card ≤ G.secondSmallestDegree at limit
    have small : G.secondSmallestDegree ≤ 10 := by omega
    exact large_shallow hc cap (by omega) small minimum big sides pair ne sc nonadj free conA conB shallow wide common pOnly qOnly
  exact missingCase (pair.trans (Finset.pair_comm _ _)) ne.symm
    (fun x xa xp => by by_contra xq; exact pOnly ⟨x,xa,xp,xq⟩) (fun x xb h => free x xb h.symm)

end Graph189SmallMixedPair
#print axioms Graph189SmallMixedPair.nonadjacent_no_upper
