import Definitions.Def_FMS1_Even_RE
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Ring

namespace Cycbp

theorem rE_eq_ceil_logb (k n : ℕ) (hk : 4 ≤ k) (hn : 3 ≤ n) :
    ((rE n k : ℕ) : ℤ) =
      ⌈Real.logb ((k : ℝ) - 1) (2 * (n : ℝ) + (k : ℝ) ^ 2 - 5 * (k : ℝ))⌉ := by sorry

end Cycbp
