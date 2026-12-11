import Definitions.Def_FMS1_Even_Upper_NonBip_Fold

namespace Cycbp

open SimpleGraph

universe u

theorem k41_four {V : Type u} (G : SimpleGraph V) (i : ℕ) :
    (∀ (u : ℕ → V) (L c : ℕ), FoldWalk G u L c → c < L → Odd L → u 0 ≠ u L → L + 2 ≤ 3 ^ i →
      (proc 4 G i).Adj (u 0) (u L)) ∧
    (∀ (u : ℕ → V) (L c : ℕ), FoldWalk G u L c → c < L →
      (L - 1 - c + 2 = c ∨ c + 2 = L - 1 - c) → L ≤ 3 ^ i → (proc 4 G i).Adj (u 0) (u L)) := by sorry

end Cycbp
