import Definitions.Def_Cycbp_Basic
import Mathlib

namespace Cycbp

open SimpleGraph

theorem k3_path_adj_le (n : ℕ) : ∀ (i : ℕ) (x y : Fin n), (proc 3 (pathGraph n) i).Adj x y →
    x.val ≤ y.val + 2 ^ i ∧ y.val ≤ x.val + 2 ^ i := by sorry

end Cycbp
