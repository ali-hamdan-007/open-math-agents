import Replay

namespace FermatEnum

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem exclude_seven_chunk : run defaultCutoff 5 ∅ 8 = true := by
  decide +kernel

end FermatEnum

#print axioms FermatEnum.exclude_seven_chunk
