import Definitions.Def_Cycbp_ChordE

namespace Cycbp

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

open SimpleGraph

variable {k : ℕ}

theorem stepF (hk5 : 5 ≤ k) {j i : ℕ} (hj2 : 2 ≤ j) (hjk : j < k) (hN : j + 2 * i + 1 = k)
    (H : HoldsCl k j i (by omega)) : JJ k j (i + 1) = ⊤ := by sorry

end Cycbp
