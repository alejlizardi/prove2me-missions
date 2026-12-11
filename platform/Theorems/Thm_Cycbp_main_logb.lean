import Definitions.Def_Cycbp_Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Cycbp

theorem main_logb (k n : ℕ) (hodd : Odd k) (hk : 5 ≤ k) (hkn : k ≤ n) :
    maxRunTime k n =
      max ((k + 1) / 2) ⌈Real.logb ((k : ℝ) - 1) ((n : ℝ) + (k : ℝ) ^ 2 - 4 * k + 2)⌉₊ := by sorry

end Cycbp
