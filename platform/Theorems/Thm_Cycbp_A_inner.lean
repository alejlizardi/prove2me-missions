import Definitions.Def_Cycbp_ChordA

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

variable {k : ℕ}

section StepA

variable (hk5 : 5 ≤ k) {j i : ℕ} (hj3 : 3 ≤ j) (hjo : j % 2 = 1) (hi : j ≤ 2 * i + 1)
  (hY : j + 2 * i + 2 ≤ k) (H : HoldsArc k j i (by omega))

include hk5 hj3 hjo hi hY H

theorem A_inner {x y : ℤ} (hx0 : -(i : ℤ) ≤ x) (hx1 : x ≤ (j : ℤ) + i) (hy0 : -(i : ℤ) ≤ y)
    (hy1 : y ≤ (j : ℤ) + i) (hp : (x + y) % 2 = 1) (n1 : ¬ (x = -(i : ℤ) ∧ y = (j : ℤ) + i))
    (n2 : ¬ (y = -(i : ℤ) ∧ x = (j : ℤ) + i)) :
    (JJ k j (i + 1)).Adj (cv (by omega) x) (cv (by omega) y) := by sorry

end StepA

end Cycbp
