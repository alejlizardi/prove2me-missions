import Definitions.Def_Cycbp_PathRound

namespace Cycbp

open SimpleGraph

namespace EvPath

theorem block_small_e {k n : ℕ} (hk : 4 ≤ k) (heven : Even k) (hn : 2 * (k - 1) ≤ n) :
    ∀ i, 2 ≤ i → ∀ (x y : Fin n), x.val < y.val → (y.val - x.val) % 2 = 1 →
      y.val - x.val ≤ (2 * (k - 1) + 1) * (k - 1) ^ (i - 2) → (PP k n i).Adj x y := by sorry

end EvPath

end Cycbp
