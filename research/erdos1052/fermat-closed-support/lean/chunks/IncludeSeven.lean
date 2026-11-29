import Replay

namespace FermatEnum

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem include_seven_chunk : run defaultCutoff 5 {7} 8 = true := by
  decide +kernel

end FermatEnum

#print axioms FermatEnum.include_seven_chunk
