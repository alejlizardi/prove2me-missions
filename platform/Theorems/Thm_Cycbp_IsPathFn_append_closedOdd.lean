import Definitions.Def_Cycbp_PathFn

namespace Cycbp

universe u

theorem IsPathFn.append_closedOdd {V : Type u} {G : SimpleGraph V} {n : ℕ} {g : ℕ → V} {u v w : V}
    (hg : IsPathFn G n g u v) (hvw : G.Adj v w) (hnew : ∀ i, i < n → g i ≠ w) :
    IsPathFn G (n + 1) (fun i => if i < n then g i else w) u w := by sorry

end Cycbp
