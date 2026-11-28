import Graph189ModerateSeven
import Graph189BothCommonSmall
import Graph189MixedUniformOrder
import Graph189FanCircumference
import Graph189LongCycleAssembly
import Graph189LastCliqueOrders
import Graph189AllHighOrders
import Graph189LayerCutoff
import Graph189ModerateEight

open SimpleGraph Finset
namespace Graph189FullProof

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem original_from_seven (hc : G.Connected)
    (cap : (univ.image (distEven G)).max' (by simp)≤1+G.secondSmallestDegree)
    (lo : 7≤G.secondSmallestDegree) : ∃a b, ∃p : G.Walk a b, p.IsHamiltonian := by
  classical
  by_contra bad
  by_cases big : 3*G.secondSmallestDegree+2<Fintype.card V
  swap
  · exact bad (Graph189ModerateSeven.original hc cap lo (by omega))
  have floor : 4*G.secondSmallestDegree≤Fintype.card V+5 := by
    by_contra! short
    exact bad (Graph189ModerateEight.original_below_four hc cap lo short)
  have upper (v : V) : G.distEven v≤1+G.secondSmallestDegree :=
    (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  have point (v : V) : G.distEven v≤G.secondSmallestDegree+1 := by
    simpa only [Nat.add_comm] using upper v
  have uncut : ∀v : V,(G.induce {u : V | u≠v}).Connected := by
    intro v
    by_contra h
    exact bad (Graph189CutH1.cut_vertex_case G hc upper (by omega) ⟨v,h⟩)
  have two := Graph189ParentConnectivity.two_of_deletions hc (by omega) uncut
  have minimum : 3≤G.minDegree := by
    by_contra! low
    obtain ⟨z,hz⟩ := G.exists_minimal_degree_vertex
    have lower := Graph189CutSides.connectivity_le_degree (G:=G) z
    have eq : G.degree z=2 := by omega
    have count := Graph189LayerCutoff.order_of_small_degree G hc z G.secondSmallestDegree point (by omega)
    rw [eq] at count
    omega
  by_cases highConn : 3≤G.vertexConnectivity
  · by_cases large : 22≤G.secondSmallestDegree
    · by_cases five : 5≤G.vertexConnectivity
      · exact bad (Graph189WidthSectors.five hc cap five (by omega))
      by_cases four : G.vertexConnectivity=4
      · by_cases high : 31≤G.secondSmallestDegree
        · exact bad (Graph189FourCut.traceable_of_31 hc cap four high)
        exact bad (Graph189WidthSectors.four hc cap four (by omega) (by omega))
      exact bad (Graph189ThreeConnectivity.traceable_ge22 hc cap large (by omega))
    have hi : G.secondSmallestDegree≤21 := by omega
    by_cases endOrder : Fintype.card V≤5*G.secondSmallestDegree-5
    · exact bad (Graph189ExteriorLeaf.three_connected_of_long_cycles hc cap lo hi endOrder
        minimum highConn (Graph189FanCycle.induced_long_cycles G))
    exact bad (Graph189LastCliqueOrders.traceable hc cap lo hi (by omega))
  have conn : G.vertexConnectivity=2 := by omega
  obtain ⟨A,B,p,q,ne,sides,conA,conB,twoA,twoB,least⟩ :=
    Graph189TwoCutSelect.exists_connected_least_cut conn (by omega) minimum lo point
  have size : ({p,q}:Finset V).card=2 := by simp [ne]
  have sc : ({p,q}:Finset V).card≤G.vertexConnectivity := by omega
  let C (H : Finset V) := ∃x∈H,∀i∈({p,q}:Finset V),G.Adj x i
  have free {H : Finset V} (absent : ¬C H) (v : V) (vh : v∈H) : ¬(G.Adj v p ∧ G.Adj v q) := by
    rintro ⟨vp,vq⟩
    apply absent
    refine ⟨v,vh,fun i hi => ?_⟩
    rcases (show i=p ∨ i=q by simpa using hi) with rfl|rfl
    · exact vp
    · exact vq
  apply bad
  by_cases a : C A
  · by_cases b : C B
    · exact Graph189SmallMixedPair.both hc cap lo minimum big sides rfl ne sc conA conB twoA twoB least a b
    by_cases adj : G.Adj p q
    · exact Graph189AdjacentPrivateCut.above_moderate hc cap sides.swap sc rfl adj lo big (free b)
    exact Graph189SmallMixedPair.nonadjacent_no_upper hc cap lo minimum big floor sides sc rfl ne adj
      conA conB a (free b) (Or.inl least)
  by_cases b : C B
  · by_cases adj : G.Adj p q
    · exact Graph189AdjacentPrivateCut.above_moderate hc cap sides sc rfl adj lo big (free a)
    exact Graph189SmallMixedPair.nonadjacent_no_upper hc cap lo minimum big floor sides.swap sc rfl ne adj
      conB conA b (free a) (Or.inr (least B A {p,q} sides.swap size))
  exact Graph189SmallPrivatePair.private_from_seven hc cap lo big minimum floor sides rfl ne sc (free a) (free b) conA conB

end Graph189FullProof
#print axioms Graph189FullProof.original_from_seven
