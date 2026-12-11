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

theorem E1 {q : ℕ} (hq1 : 1 ≤ q) (hqN : q + 2 ≤ j + 2 * i + 1) :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) ((q : ℤ) - i)) := by sorry

end StepE

end Cycbp
