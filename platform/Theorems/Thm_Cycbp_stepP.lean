import Definitions.Def_Cycbp_ChordP

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

variable {k : ℕ}

section StepP

variable (hk5 : 5 ≤ k) {j i : ℕ} (hi : 1 ≤ i) (hX : 2 * i + 2 ≤ j) (hjh : 2 * j + 1 ≤ k)
  (H : HoldsBip k j i (by omega))

include hk5 hi hX hjh H

theorem stepP (hX3 : 2 * i + 3 ≤ j) : HoldsBip k j (i + 1) (by omega) := by sorry

end StepP

end Cycbp
