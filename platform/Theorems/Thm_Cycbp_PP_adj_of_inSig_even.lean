import Definitions.Def_Cycbp_PathRound

namespace Cycbp

open SimpleGraph

namespace EvPath

end EvPath

theorem PP_adj_of_inSig_even {k n : ℕ} (hk : 4 ≤ k) (heven : Even k) (hn : 2 * (k - 1) ≤ n)
    {i : ℕ} (hi : 1 ≤ i) {x y : Fin n} (hxy : x.val < y.val)
    (hX : InSig k (((k : ℤ) - 1) ^ i - ((y.val : ℤ) - x.val))) : (PP k n i).Adj x y := by sorry

end Cycbp
