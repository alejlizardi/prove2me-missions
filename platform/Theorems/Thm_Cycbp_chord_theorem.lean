import Definitions.Def_Cycbp_ChordBase

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

variable {k : ℕ}

theorem chord_theorem (hk5 : 5 ≤ k) (hko : k % 2 = 1) {j : ℕ} (hj2 : 2 ≤ j) (hjh : j ≤ (k - 1) / 2) :
    JJ k j ((k - 1) / 2 - j / 2 + 1) = ⊤ := by sorry

end Cycbp
