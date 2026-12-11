import Definitions.Def_Cycbp_ChordA

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

variable {k : ℕ}

theorem stepL (hk5 : 5 ≤ k) {j i r : ℕ} (hjo : j % 2 = 1) (hY : j + 2 * i + 2 = k)
    (H : HoldsLast k j i r (by omega)) : JJ k j (r + 1) = ⊤ := by sorry

end Cycbp
