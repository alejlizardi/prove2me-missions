import Definitions.Def_Cycbp_ChordE

namespace Cycbp

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

open SimpleGraph

variable {k : ℕ}

theorem Cl_one_two (hk5 : 5 ≤ k) : HoldsCl k 2 1 (by omega) := by sorry

end Cycbp
