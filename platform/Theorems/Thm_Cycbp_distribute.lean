import Definitions.Def_Cycbp_PathRound
import Mathlib.Tactic.LinearCombination

namespace Cycbp

open SimpleGraph

theorem distribute (B : ℕ) : ∀ T α β : ℕ, α + β ≤ T * B →
    ∃ a c : ℕ → ℕ, (∀ j, j < T → a j + c j ≤ B) ∧
      ∑ j ∈ Finset.range T, a j = α ∧ ∑ j ∈ Finset.range T, c j = β := by sorry

end Cycbp
