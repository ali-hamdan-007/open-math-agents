import ReplayChunks
import IncludeSeven
import ExcludeSeven

namespace FermatEnum

private theorem no_five_root_pick : cylinderPick defaultCutoff ∅ 6 = some 7 := by
  decide +kernel

theorem no_five_run_assembled : run defaultCutoff 6 ∅ 6 = true :=
  run_succ_of_chunks defaultCutoff 5 ∅ 6 7 no_five_root_pick include_seven_chunk exclude_seven_chunk

theorem no_five_cylinder_assembled : CylinderClosed ∅ 6 :=
  cylinder_closed_of_pick defaultCutoff ∅ 6 7 no_five_root_pick
    (cylinder_closed_of_run defaultCutoff 5 {7} 8 include_seven_chunk)
    (cylinder_closed_of_run defaultCutoff 5 ∅ 8 exclude_seven_chunk)

end FermatEnum

#print axioms FermatEnum.no_five_run_assembled
#print axioms FermatEnum.no_five_cylinder_assembled
