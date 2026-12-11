import Definitions.Def_Cycbp_PathRound
import Mathlib.Tactic.LinearCombination

namespace Cycbp

open SimpleGraph

theorem block_sum {k n : ℕ} (hk5 : 5 ≤ k) (hodd : k % 2 = 1) (hn : 2 * (k - 1) ≤ n) :
    ∀ i, 2 ≤ i → ∀ (x y : Fin n) (e : ℕ → ℕ), (∀ j, j < (k - 1) ^ (i - 2) → S2 k (e j)) →
      x.val + ∑ j ∈ Finset.range ((k - 1) ^ (i - 2)), e j = y.val → (PP k n i).Adj x y := by sorry

end Cycbp
