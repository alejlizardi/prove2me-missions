import Definitions.Def_Cycbp_ChordE

namespace Cycbp

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

open SimpleGraph

variable {k : ℕ}

section StepE

variable (hk5 : 5 ≤ k) {j i : ℕ} (hj2 : 2 ≤ j) (hje : j % 2 = 0) (hi : 1 ≤ i)
  (hY : j + 2 * i + 3 ≤ k) (H : HoldsCl k j i (by omega))

include hk5 hj2 hje hi hY H

theorem stepE : HoldsCl k j (i + 1) (by omega) := by sorry

end StepE

end Cycbp
