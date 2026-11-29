import Graph189ActualTree
import Graph189CutUniformLongCycleAssembly
import Graph189LowDegreeOriginal
import Graph189ThreeOriginal
import Graph189FourOriginal
import Graph189FiveOriginalCompact
import Graph189SixOriginal
import Graph189ModerateSeven
open SimpleGraph Finset
namespace Graph189CompleteTree
theorem allDegreeCircumferenceApplication : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1.H2 := by
  intro V _ _ _ G _ connected point low upper minimum connectivity cycles
  have cap : (Finset.univ.image (SimpleGraph.distEven G)).max' (by simp) ≤ 1 + G.secondSmallestDegree := by
    apply Finset.max'_le
    intro value mem
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp mem
    exact point x
  exact Graph189ExteriorLeaf.three_connected_of_long_cycles_unbounded_189 connected cap low upper minimum connectivity cycles

theorem largeOrder : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1.H2 := Graph189ActualTree.registeredLargeOrder allDegreeCircumferenceApplication
#print axioms largeOrder
theorem cutVertex : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2.H1 := by
  intro V _ _ _ G _ hc cap large cut
  exact Graph189CutH1.cut_vertex_case G hc cap large cut

theorem moderateOrder : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1.H1 := by
  intro V _ _ _ G _ hc point _ _ upper
  classical
  have cap := Graph189SplitLow.maximum_bound point
  by_cases a : G.secondSmallestDegree≤2
  · exact Graph189LowDegreeResidual.traceable_low_degree hc cap a
  by_cases b : G.secondSmallestDegree=3
  · exact Graph189ThreeOriginal.traceable_three hc cap b
  by_cases c : G.secondSmallestDegree=4
  · exact Graph189FourOriginal.traceable_four hc cap c
  by_cases d : G.secondSmallestDegree=5
  · exact Graph189FiveOriginalCompact.traceable_five hc cap d
  by_cases e : G.secondSmallestDegree=6
  · exact Graph189SixOriginal.traceable_six hc cap e
  exact Graph189ModerateSeven.original hc cap (by omega) upper

theorem original : Graph189ParentAssembly.ExactStatement.{u} :=
  OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2.main cutVertex (OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1.main moderateOrder largeOrder)
#print axioms original
end Graph189CompleteTree
