import Definitions.Def_Cycbp_Basic

namespace Cycbp

open SimpleGraph

theorem k3_adj_of_walk {V : Type*} (G : SimpleGraph V) (i : ℕ) :
    ∀ {x y : V} (p : G.Walk x y), p.length ≤ 2 ^ i → x = y ∨ (proc 3 G i).Adj x y := by sorry

end Cycbp
