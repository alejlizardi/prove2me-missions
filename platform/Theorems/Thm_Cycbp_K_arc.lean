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

theorem K_arc {x y : ℤ} (hx0 : -(g : ℤ) ≤ x) (hx1 : x ≤ (j : ℤ) + g) (hy0 : -(g : ℤ) ≤ y)
    (hy1 : y ≤ (j : ℤ) + g) (hxy : x ≠ y) (n1 : ¬ (x = -(g : ℤ) ∧ y = (j : ℤ) + g))
    (n2 : ¬ (y = -(g : ℤ) ∧ x = (j : ℤ) + g)) :
    (JJ k j (g + 1)).Adj (cv (by omega) x) (cv (by omega) y) := by sorry

end StepK

end Cycbp
