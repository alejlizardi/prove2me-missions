import Definitions.Def_Cycbp_PathRound
import Mathlib.Tactic.LinearCombination

namespace Cycbp

open SimpleGraph

theorem pathGraph_kpath_ends {k n : ℕ} (hk : 2 ≤ k) {x y : Fin n}
    (h : HasKPath (pathGraph n) k x y) :
    y.val = x.val + (k - 1) ∨ x.val = y.val + (k - 1) := by sorry

end Cycbp
