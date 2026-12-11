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

theorem P_inner {x y : ℤ} (hx : Wm j i x) (hy : Wm j i y) (hb : BicP j x y) (hg : ¬ Gap j i x y) :
    (JJ k j (i + 1)).Adj (cv (by omega) x) (cv (by omega) y) := by sorry

end StepP

end Cycbp
