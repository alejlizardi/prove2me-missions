import Definitions.Def_Cycbp_ChordP

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

variable {k : ℕ}

theorem stepP_hub (hk5 : 5 ≤ k) {j i : ℕ} (hi : 1 ≤ i) (hXe : 2 * i + 2 = j) (hjh : 2 * j + 1 ≤ k)
    (H : HoldsBip k j i (by omega)) : HoldsHub k j (i + 1) (by omega) := by sorry

end Cycbp
