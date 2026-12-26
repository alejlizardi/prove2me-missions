import Definitions.Def_RhoMinK_Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace RhoMinK

theorem rhoMinK_le_logb (k n : ℕ) (hk : 3 ≤ k) (hn : 2 ≤ n) :
    (rhoMinK k n : ℝ) ≤ (12 * 2 ^ k - 4) * Real.logb 2 n := by sorry

end RhoMinK
