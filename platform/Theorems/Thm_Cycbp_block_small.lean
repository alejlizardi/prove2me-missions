import Definitions.Def_Cycbp_PathRound
import Mathlib.Tactic.LinearCombination

namespace Cycbp

open SimpleGraph

theorem block_small {k n : ℕ} (hk5 : 5 ≤ k) (hodd : k % 2 = 1) (hn : 2 * (k - 1) ≤ n) :
    ∀ i, 2 ≤ i → ∀ (x y : Fin n), x.val < y.val →
      y.val - x.val ≤ 2 * (k - 1) * (k - 1) ^ (i - 2) → (PP k n i).Adj x y := by sorry

end Cycbp
