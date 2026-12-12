import VerifiedCounts

namespace T21.General
open T21.VerifiedCounts

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem posets_four : posets 4 = 219 := by
  rw [compute_correct]
  decide +kernel

theorem posets_five : posets 5 = 4231 := by
  rw [compute_correct]
  decide +kernel

end T21.General
