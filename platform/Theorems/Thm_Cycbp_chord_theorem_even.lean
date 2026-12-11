import Definitions.Def_Cycbp_ChordBase

namespace Cycbp

open SimpleGraph

variable {k : ℕ}

theorem chord_theorem_even (hk6 : 6 ≤ k) (hke : k % 2 = 0) {j : ℕ} (hj2 : 2 ≤ j) (hje : j % 2 = 0)
    (hjh : 2 * j ≤ k) : JJ k j ((k - j) / 2 + 1) = ⊤ := by sorry

end Cycbp
