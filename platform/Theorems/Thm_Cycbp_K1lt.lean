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

theorem K1lt {x y : ℤ} (hx0 : -(g : ℤ) ≤ x) (hy1 : y ≤ (j : ℤ) + g) (hxg : x ≠ g) (hyg : y ≠ g)
    (hlt : x < y) (hb : ¬ BicP j x y) :
    (JJ k j (g + 1)).Adj (cv (by omega) x) (cv (by omega) y) := by sorry

end StepK

end Cycbp
