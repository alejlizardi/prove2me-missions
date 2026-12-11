import Definitions.Def_Cycbp_PathRound
import Mathlib.Tactic.LinearCombination

namespace Cycbp

open SimpleGraph

theorem signed_diff {k n : ℕ} (hk5 : 5 ≤ k) :
    ∀ i, 1 ≤ i → ∀ x y : Fin n, (PP k n i).Adj x y →
      InSig k (((k : ℤ) - 1) ^ i - ((y.val : ℤ) - x.val)) := by sorry

end Cycbp
