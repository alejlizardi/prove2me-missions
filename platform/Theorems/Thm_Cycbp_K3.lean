import Definitions.Def_Cycbp_ChordP

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

variable {k : ℕ}

section StepK

variable (hk5 : 5 ≤ k) {j g : ℕ} (hg2 : 2 ≤ g) (hj : j = 2 * g) (hjh : 2 * j + 1 ≤ k)
  (H : HoldsHub k j g (by omega))

include hk5 hg2 hj hjh H

section K3

variable (hY : 2 * j + 3 ≤ k)
include hY

theorem K3 {v : ℤ} (h0 : -(g : ℤ) ≤ v) (h1 : v ≤ (j : ℤ) + g - 1) :
    (JJ k j (g + 1)).Adj (cv (by omega) (-(g : ℤ) - 1)) (cv (by omega) v) := by sorry

end K3

end StepK

end Cycbp
