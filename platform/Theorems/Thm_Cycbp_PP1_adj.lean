import Definitions.Def_Cycbp_PathRound
import Mathlib.Tactic.LinearCombination

namespace Cycbp

open SimpleGraph

theorem PP1_adj {k n : ℕ} (hk : 3 ≤ k) {x y : Fin n} :
    (PP k n 1).Adj x y ↔
      (x.val + 1 = y.val ∨ y.val + 1 = x.val ∨ x.val + (k - 1) = y.val ∨ y.val + (k - 1) = x.val) := by sorry

end Cycbp
