import Definitions.Def_Cycbp_ChordA

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

variable {k : ℕ}

theorem Arc_finish (hk5 : 5 ≤ k) (hko : k % 2 = 1) {j : ℕ} (hj3 : 3 ≤ j) (hjo : j % 2 = 1)
    {i₀ : ℕ} (hi : j ≤ 2 * i₀ + 1) (hroom : j + 2 * i₀ + 2 ≤ k) (H : HoldsArc k j i₀ (by omega)) :
    JJ k j ((k - 2 - j) / 2 + 2) = ⊤ := by sorry

end Cycbp
