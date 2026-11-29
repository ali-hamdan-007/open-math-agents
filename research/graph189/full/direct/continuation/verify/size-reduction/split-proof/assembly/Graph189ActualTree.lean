import Graph189SplitCut
import Graph189SplitLow
import Graph189SplitPrivate
import Graph189CutPrivateReduction
import Graph189CutLowReduction
import Graph189CheckedMixedCut
import Graph189CheckedHighWidth
import Graph189MixedLeaf
import Graph189ModerateEight
import Graph189FanCircumference
import Graph189LastCliqueOrders
import Graph189LargeThree
import Graph189LargeFloor
import Graph189LargeFour
import Graph189LargeFiveBounded
import Graph189LargeRatio
import Graph189LargeBounds
import Graph189LargeContradiction

open SimpleGraph Finset
namespace Graph189ActualTree
theorem leafR1H4R1H1R1H1 : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro V _ _ _ G _ hc cap degree large
  exact Graph189SplitLow.through_five hc cap degree large

theorem leafR1H4R1H1R1H2 : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro V _ _ _ G _ hc cap degree large
  exact Graph189SplitLow.six hc cap degree large

theorem leafR1H4R1H1 : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1.H1 :=
  OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H1_R1.main leafR1H4R1H1R1H1 leafR1H4R1H1R1H2
theorem leafR1H4R1H2 : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1.H2 := by
  intro V _ _ _ G _ hc point seven large two branch
  classical
  rcases branch with small | ⟨_, short⟩
  · obtain ⟨z, hz⟩ := G.exists_minimal_degree_vertex
    have lower := Graph189CutSides.connectivity_le_degree (G := G) z
    have degree : G.degree z = 2 := by omega
    have localBound (v : V) : G.distEven v ≤ G.secondSmallestDegree + 1 := by
      simpa only [Nat.add_comm] using point v
    have count := Graph189LayerCutoff.order_of_small_degree G hc z G.secondSmallestDegree localBound (by omega)
    rw [degree] at count
    omega
  · have cap : (univ.image (distEven G)).max' (by simp) ≤ 1 + G.secondSmallestDegree := by
      apply max'_le
      intro value mem
      obtain ⟨x, _, rfl⟩ := mem_image.mp mem
      exact point x
    exact Graph189ModerateEight.traceable_below_four hc cap seven two short

theorem leafR1H4R1H3R1H1 : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
  exact Graph189SplitCut.selectCut

theorem leafR1H4R1H3R1H2 : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
  exact Graph189SplitCut.commonPair

theorem leafR1H4R1H3R1H3R1H1 : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := Graph189MixedLeaf.adjacent

theorem leafR1H4R1H3R1H3R1H2 : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := Graph189MixedLeaf.routes

theorem leafR1H4R1H3R1H3R1H3 : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H3 := Graph189MixedLeaf.census

theorem leafR1H4R1H3R1H3 : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1.H3 :=
  OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.main leafR1H4R1H3R1H3R1H1 leafR1H4R1H3R1H3R1H2 leafR1H4R1H3R1H3R1H3
theorem leafR1H4R1H3R1H4R1H1 : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1.H1 := Graph189SplitPrivate.cleanSide

theorem leafR1H4R1H3R1H4R1H2 : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1.H2 := Graph189SplitPrivate.dirtySides

theorem leafR1H4R1H3R1H4 : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1.H4 :=
  OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1.main leafR1H4R1H3R1H4R1H1 leafR1H4R1H3R1H4R1H2
theorem leafR1H4R1H3 : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1.H3 :=
  OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1.main leafR1H4R1H3R1H1 leafR1H4R1H3R1H2 leafR1H4R1H3R1H3 leafR1H4R1H3R1H4
theorem leafR1H4R1H4R1H1 : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro V _ _ _ G _ hc point hk n conn
  exact Graph189LargeThree.three hc point hk n conn

theorem leafR1H4R1H4R1H2 : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro V _ _ _ G _ hc point hk conn bad
  exact Graph189LargeFloor.result hc point hk conn bad

theorem leafR1H4R1H4R1H3 : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H4_R1.H3 := by
  intro V _ _ _ G _ hc point hk conn floor
  exact Graph189LargeFour.result hc point hk conn floor

theorem leafR1H4R1H4R1H4R1H1 : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro V _ _ _ G _ hc point lo hi conn floor
  exact Graph189LargeFiveBounded.result hc point lo hi conn floor

theorem leafR1H4R1H4R1H4R1H2 : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro V _ _ _ G _ hc point hk high
  exact Graph189LargeRatio.result hc point hk high

theorem leafR1H4R1H4R1H4R1H3 : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro V _ _ _ G _ hc point hk hs ratio bad
  exact Graph189LargeBounds.result hc point hk hs ratio bad

theorem leafR1H4R1H4R1H4R1H4 : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro V _ _ _ G _ hc point hk hs ratio bounds
  exact Graph189LargeContradiction.result hc point hk hs ratio bounds

theorem leafR1H4R1H4R1H4 : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H4_R1.H4 :=
  OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.main leafR1H4R1H4R1H4R1H1 leafR1H4R1H4R1H4R1H2 leafR1H4R1H4R1H4R1H3 leafR1H4R1H4R1H4R1H4
theorem leafR1H4R1H4 : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1.H4 :=
  OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H4_R1.main leafR1H4R1H4R1H1 leafR1H4R1H4R1H2 leafR1H4R1H4R1H3 leafR1H4R1H4R1H4
theorem leafR1H4 : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1.H4 :=
  OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1.main leafR1H4R1H1 leafR1H4R1H2 leafR1H4R1H3 leafR1H4R1H4
#print axioms leafR1H4
theorem leafR1H1 : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1.H1 := by
  intro V _ _ G _
  exact Graph189FanCycle.induced_long_cycles G

theorem leafR1H3 : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1.H3 := by
  intro V _ _ _ G _ connected point low high order
  have cap : (Finset.univ.image (SimpleGraph.distEven G)).max' (by simp) ≤ 1 + G.secondSmallestDegree := by
    apply Finset.max'_le
    intro value mem
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp mem
    exact point x
  exact Graph189LastCliqueOrders.traceable connected cap low high order

theorem registeredLargeOrder (cycleApplication : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1.H2) : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1.H2 :=
  OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1.main leafR1H1 cycleApplication leafR1H3 leafR1H4
#print axioms registeredLargeOrder
end Graph189ActualTree
