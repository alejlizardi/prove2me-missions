import Definitions.Def_Cycbp_ChordA

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

variable {k : ℕ}

theorem Arc_one_three (hk5 : 5 ≤ k) : HoldsArc k 3 1 (by omega) := by sorry

end Cycbp
