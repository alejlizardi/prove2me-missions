import Definitions.Def_Cycbp_PathRound

namespace Cycbp

open SimpleGraph

namespace EvPath

theorem PP2_of_S2_e {k n : ℕ} (hk : 4 ≤ k) (hn : 2 * (k - 1) ≤ n)
    {x y : Fin n} (hxy : x.val < y.val) (h : S2 k (y.val - x.val)) : (PP k n 2).Adj x y := by sorry

end EvPath

end Cycbp
