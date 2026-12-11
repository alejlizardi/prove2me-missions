import Definitions.Def_Cycbp_ChordP

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

variable {k : ℕ}

theorem Bip_one (hk5 : 5 ≤ k) {j : ℕ} (hj4 : 4 ≤ j) (hjk : j + 2 ≤ k) : HoldsBip k j 1 (by omega) := by sorry

end Cycbp
